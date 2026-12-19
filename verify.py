# SPDX-License-Identifier: Apache-2.0
"""Build in isolation. Never use checked-in data as input to a measurement."""
from pathlib import Path
import argparse, os, shutil, subprocess, sys, tempfile, json

root = Path(__file__).resolve().parent
parser = argparse.ArgumentParser()
parser.add_argument("suite", choices=["math", "native", "lean", "all"], nargs="?", default="math")
args = parser.parse_args()
if not __debug__ or os.getenv("PYTHONOPTIMIZE"):
    sys.exit("Run Python with assertions enabled")

def execute(*argv, **kw):
    subprocess.run(argv, cwd=work, check=True, **kw)

def compare(name):
    actual = (work/name).read_text(encoding="utf-8-sig").strip()
    expected = (root/"data"/name).read_text(encoding="utf-8-sig").strip()
    if name.endswith(".json"):
        actual, expected = map(json.loads, (actual, expected))
    if actual != expected:
        sys.exit(f"FAIL: generated {name} differs from the reference")
    print("PASS", name, flush=True)

def script(name):
    execute(sys.executable, "-I", root/"tests"/(name+".py"), stdout=subprocess.DEVNULL)

def native(name):
    src = root/"tests"/(name+".cpp")
    exe = work/(name+(".exe" if os.name=="nt" else ""))
    compiler = os.environ.get("CXX", "cl" if os.name=="nt" else "c++")
    if Path(compiler).stem.lower()=="cl":
        execute(compiler, "/nologo", "/std:c++20", "/EHsc", "/O2", "/I"+str(root/"src"), src, "/Fe:"+str(exe))
    else:
        execute(compiler, "-std=c++20", "-O2", "-I", root/"src", src, "-o", exe)
    if name=="witness":
        with (work/"witness.csv").open("wb") as output:
            execute(exe, stdout=output)
    else:
        execute(exe)

with tempfile.TemporaryDirectory(prefix="workspace check ") as tmp:
    work = Path(tmp)
    if args.suite in ("math","all"):
        for task, result in [("audit","audit.json"), ("attack","attacks.json"), ("scale","scale.csv")]:
            script(task)
            compare(result)
    if args.suite in ("native","all"):
        native("comparison")
        script("check")
        compare("sessions.csv")
        compare("matrix.json")
        native("oracle")
        native("witness")
        script("threshold")
        for f in ["witness.csv","group.csv","summary.json","budgets.csv","paths.csv"]:
            compare(f)
    if args.suite in ("lean","all"):
        lean = os.environ.get("LEAN") or shutil.which("lean")
        if not lean:
            sys.exit("Set LEAN and LEAN_PATH or run under lake env")
        with (work/"lean.txt").open("wb") as output:
            execute(lean, "-DwarningAsError=true", root/"proof/Capacity.lean", stdout=output)
        compare("lean.txt")
print("Verified", args.suite)
