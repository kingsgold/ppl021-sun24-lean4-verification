# PPL 021 (Sun 24-Conjecture): Pure-Init Lean 4.36.0 Verification up to 2^23 and All-Height Kernel Classification

**Author:** Zining Li (`Independent Researcher`, GitHub: `@kingsgold`)  
**Target Repository:** <https://github.com/kingsgold/ppl021-sun24-lean4-verification>  
**Release:** `v1.0.0` (`2026-12-31`)  
**License:** MIT (code) / CC-BY-4.0 (documentation and certificates)  

## Summary of Verified Results

Pure-Init Lean 4.36.0 verification (`r04_codex`, 12 modules, 173 explicit theorems, single-core `leanchecker -v`, 0 `sorry`/0 `native_decide`) for Zhi-Wei Sun's 24-conjecture (PPL 021):
- Machine-checks the original conjecture for all **`0 <= n <= 2^23 (8,388,608)`**.
- Extends primitive kernel classification from 4,096 to `2^23` at arbitrary height `k >= 1` (`n = 16^k * m`, `16 nmid m`): **7 `P`-exceptional** and **29 `G`-exceptional** kernels (7 subset of 29), all with valid original-conjecture witnesses.

## Honest Scope & Open Boundaries

The global universal Sun 24-conjecture remains OPEN; results cover the stated bounded verification range and kernel exceptions only.

## Hygiene & Cold-Audit Record

- Packaged clean source/certificate files: `29` (109,431 bytes uncompressed; `17` `.lean` files scanned).
- Privacy/internal-path hits: `0` | Compiled binary hits: `0` | Forbidden Lean token hits (`sorry`/`admit`/`native_decide`/`axiom`): `0`.
- Local standalone check on staged bundle: `SYNTAX_AND_JSON_PASS` (`py_checked=4 err=0, json_checked=0 err=0; upstream cold audit receipts all_passed=True.`).
- Lean 4.36.0 / 4.37.1 proofs were previously cold-checked with `lean --trust=0` / `leanchecker -v` in isolated single-core verification runs.

## Reproduction

Inspect the per-round subdirectories included here and run their included verification scripts (Python 3 / C++17 / Lean 4.36.0+ as applicable). No proprietary datasets, internal paths, pre-built binaries, or external API keys are required.
