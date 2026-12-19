# Reproduction

[简体中文复现指南](docs/reproduce.zh-CN.md)

Run commands from the repository root. No installation, network access or package downloads are performed by verify.py. The verifier uses temporary output directories and compares regenerated files with data/. Failure exits nonzero. It normalizes line endings and outer whitespace, compares JSON as parsed values and checks all other rows as text. Use ordinary Python 3.10+ with assertions enabled.

| Command | What runs | Extra requirements |
|---|---|---|
| python verify.py math | small models, exact counts, scale calculations | none |
| python verify.py native | three compiled drivers, fresh tables, planning and threshold checks | C++20 and about 1.2 GiB available RAM |
| python verify.py lean | elaborate Capacity.lean with warnings as errors and compare 12 axiom reports | Lean and compiled Mathlib |
| python verify.py all | all three suites | all of the above |

## Native

On 64-bit Windows with Visual Studio 2022 C++ build tools, run the following in PowerShell. The wrapper locates the compiler. Use the second command only after configuring Lean.

~~~powershell
.\tests\windows.cmd native
.\tests\windows.cmd all
~~~

From an x64 developer prompt use the Python commands directly. The alternative C++ compiler branch accepts a single CXX executable with GCC-style flags. The tested platform is Windows x64, Python 3.13 and MSVC /O2. The GitHub workflow schedules math and native only. The math and native suites have also run on GitHub Actions.

## Proof

The tested Lean version is 4.36.0. Mathlib revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842 and its dependencies must already be built. From a compatible Mathlib project run the following, replacing the path with an absolute path to this repository.

~~~sh
lake env python /path/to/recoverable-workspace/verify.py lean
~~~

Alternatively set LEAN to the absolute Lean executable and LEAN_PATH to the platform-separated list of compiled library directories for Mathlib and its dependencies. The project needs no writes to that environment. Inspect [the signatures](proof/Capacity.lean) alongside [the proof map](docs/proofs.md). An axiom report alone does not establish that a theorem specifies the intended program.

## Inspect the generated data

The [experiment guide](docs/experiments.md) lists columns and seeds. The native suite creates fresh CSV files before running any summary checks. To retain a run, compile tests/comparison.cpp, tests/oracle.cpp and tests/witness.cpp separately with src on the include path. Run them in that order in an empty directory, redirecting witness standard output to witness.csv. Run check.py and threshold.py from that same working directory by absolute script path. Never use data/ as the output directory.

## Typeset

From paper/ run **tectonic main.tex** with a populated TeX bundle. For offline builds use **tectonic --only-cached main.tex**. The PDF includes vector plots in the source. Rebuilding it may change metadata. Numerical results are compared separately.
