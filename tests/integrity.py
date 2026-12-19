# SPDX-License-Identifier: Apache-2.0
"""Check an unmodified archive tree, including hidden files."""
from pathlib import Path
import hashlib
import re

root = Path(__file__).resolve().parents[1]
entries = {}
for line in (root / "SHA256SUMS").read_text(encoding="utf-8").splitlines():
    digest, sep, name = line.partition("  ")
    if not (sep and re.fullmatch("[a-f0-9]{64}", digest) and name and name not in entries):
        raise SystemExit("Invalid manifest line")
    entries[name] = digest

actual = {}
for path in root.rglob("*"):
    name = path.relative_to(root).as_posix()
    if name == ".git" or name.startswith(".git/"):
        continue
    if path.is_symlink():
        raise SystemExit("Unexpected symlink: " + name)
    if path.is_file() and name != "SHA256SUMS":
        actual[name] = hashlib.sha256(path.read_bytes()).hexdigest()
if actual != entries:
    for name in sorted(actual.keys() | entries.keys()):
        if actual.get(name) != entries.get(name):
            print("Mismatch:", name)
    raise SystemExit(1)
print("Verified", len(actual), "files")
