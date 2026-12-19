# Recoverable workspace in sorted arrays

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25401931.svg)](https://doi.org/10.5281/zenodo.25401931)

**English** · [简体中文](README.zh-CN.md) · [中文论文](paper/zh-CN.md)

**MoZiling8 · Independent Researcher**  
Artifact 0.1.0 · [Licensing](LICENSING.md) · [Citation](CITATION.cff) · [BibTeX](references.bib)

**How many records must a program write to borrow space from a full array and return every bit to its original address?**

[Read the paper](paper/main.pdf) · [Proof map](docs/proofs.md) · [Reproduce](REPRODUCE.md) · [Experiment guide](docs/experiments.md) · [Research history](docs/history.md)

This research preprint studies a deterministic program with a constant number of external words. It opens a zeroed workspace inside two sorted runs, serves arbitrary online reads and overwrites, then restores the host exactly. We charge every distinct address ever written during the session, including temporary writes, even if closing removes every trace.

## A gap you can reproduce

Take 134,217,728 sorted records with 27 key bits and 27 payload bits. Borrow 2,880 words of 27 bits with at most 64 external words. Allow arbitrary addresses. Keep overwrites within four full array scans per call.

| Read budget | Worst-case footprint in records | Evidence |
|---|---:|---|
| Up to four scans | At most **2,047** | Explicit construction, executed on four hosts |
| At most four probes | At least **2,062** | Counting argument for every qualifying program |
| One probe in our fast window | **3,111** | Specific implementation |

The guaranteed gap is at least **15 records**. The measured difference of 1,064 includes implementation costs. An overwrite also pays for any searches it performs. Reversing the roles of reads and overwrites gives the same lower bound. Keeping overwrites fast while relaxing only reads removes the unbounded second-order gain.

The scan can be expensive. On the early-rise host a full replacement took 167,732,708 probes against 5,760 for the fast window. [Inspect all eight sessions](data/witness.csv). No runtime or page-write advantage is claimed.

## Capacity

Let L = log₂ N, λ = log₂ L and b be the record width. Write P for the smaller probe scale, capped at ⌈L⌉. With arbitrary addresses the optimal work bits per reserved record are

$$
L+\lambda-\frac{L}{b}\log_2(L/P)+O(1).
$$

Theorem 1 covers a finite menu of permitted write sets as well. It assumes a linear number of work bits, logarithmic record width, linear opening and closing costs, and sufficiently large fixed resource constants. A bounded loss from the unrestricted slow optimum requires both budgets to grow at least logarithmically. This is an additive error guarantee.

## Try a check

~~~sh
python verify.py math
~~~

Python 3.10+ suffices for the arithmetic suite. The [full instructions](REPRODUCE.md) include C++20 experiments and Lean. A fresh build compares with reference data. The materialized testing oracle has extra storage and supplies no answers to the kernel.

| Directory | Contents |
|---|---|
| [paper](paper/main.tex) | English manuscript, proofs, diagrams and references |
| [src](src) | Shared kernels for regular groups, scans and window baselines |
| [tests](tests) | Seeded comparisons, bit-level oracle, independent witness and counterexamples |
| [proof](proof/Capacity.lean) | Selected machine-checked counting and recovery lemmas |
| [data](data) | Raw session tables, arithmetic checks and expected Lean output |

## Citing the research

> MoZiling8 (2026). *Recoverable workspace in sorted arrays* (0.1.0) [Software]. Zenodo. [10.5281/zenodo.25401931](https://doi.org/10.5281/zenodo.25401931)

Use the [version DOI](https://doi.org/10.5281/zenodo.25401931) to reproduce these results. The [all-versions DOI](https://doi.org/10.5281/zenodo.25401930) follows the project across releases.

The bilingual artifact combines the English preprint (draft 0.1.0-rc.3), a Chinese presentation of the proofs, software and data. Cite the artifact for reproducibility and the preprint for theory. See [BibTeX](references.bib).

## Status and credit

This research preprint has not undergone external peer review. The project initiator supplied the research direction. OpenAI ChatGPT (Codex) contributed substantially to derivations, counterexample searches, implementations, tests and writing.

The software and proof scripts use [Apache 2.0](LICENSE). The paper, documentation and licensable rights in the experimental data use [CC BY 4.0](LICENSES/CC-BY-4.0.txt). See [scope and attribution](LICENSING.md) and [NOTICE](NOTICE). Academic citation is appreciated. Run **python tests/integrity.py** on a clean extraction to check the byte manifest. Read [provenance and limitations](docs/provenance.md) before interpreting the checks.
