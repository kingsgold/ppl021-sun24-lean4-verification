# Sun 24 / PPL-021: Pure-Init Lean 4.36.0 Verification and Obstruction Proofs

Author: Zining Li (Independent Researcher)
Version: 1.0.0
License: MIT (code) / CC-BY-4.0 (documentation and data)

This package formalizes bounded verification, all-height kernel classification, finite-table obstruction proofs, and residue-class two-square gap theorems for Zhi-Wei Sun's 24-conjecture (PPL-021): every natural number n admits nonnegative integers x, y, z, w with n = x^2 + y^2 + z^2 + w^2 such that both x and x + 24y are perfect squares.

## Scope and Honest Boundaries

- The universal Sun 24-conjecture for all nonnegative integers remains open.
- Lean 4.36.0 proves the conjecture directly for all 0 <= n <= 2^23 (8,388,608) and classifies primitive cores m <= 2^23 (16 does not divide m) at every tower height n = 16^k * m.
- At k = 0, there are 33 P-exceptions and 54 G-exceptions. At every k >= 1, 7 cores fail P (and force y = 0 in every Sun witness), while 29 cores fail G (the 7 P-exceptions plus 22 cores that admit y > 0 with 3 | z and 3 | w). All 29 cores admit valid original-conjecture witnesses.
- `AllPairs.gap48` proves that for every residue class modulo 48 and every K, H, there exists n > max(K, H) in that class satisfying G such that no integer in [n - K, n] is a sum of two squares. This asserts existence of arbitrarily large n per class, not a universal statement for all sufficiently large n.
- `Obstacle.lean` and `Escape.lean` prove that any fixed finite table of positive parameter pairs fails even P along arbitrarily large G inputs in every primitive class modulo 48.

## Layout

- `lean/`: 14 pure-`Init` Lean 4.36.0 modules (`Sun24`, `Primitive`, `Bridge`, `Inert`, `Bounds`, `Board`, `Closed`, `Obstacle`, `Escape`, `Avoid`, `Windows`, `Masks`, `Range`, `AllPairs`), totaling 189 explicit theorems (173 core modules + 16 finite-table obstruction modules).
- `checks/`: consumer-side contract (`Contract.lean`), 4 Lean kernel negative controls (`FailP.lean`, `FailG.lean`, `FailGuard.lean`, `FailWindow.lean`), and 2 independent C++17 enumerators (`factors.cpp`, `roots.cpp`).
- `data/exceptions_29.json`: explicit original-conjecture witnesses for all 29 persistent G-exceptional cores.
- `verify_all.py` and `reproduce_all.sh`: single-command cold verification suite.
- `lakefile.toml`, `lean-toolchain`: pinned Lean 4.36.0 build manifest.

## Kernel Options Note

All 14 modules use `Init` only and contain zero `sorry`, `admit`, `native_decide`, `axiom`, `unsafe`, `implemented_by`, `run_tac`, `run_cmd`, `extern`, `meta`, or `partial` tokens. Two modules raise Lean resource bounds for `decide +kernel` bitmask reduction:

- `lean/Closed.lean`: `set_option maxRecDepth 8192`, `set_option maxHeartbeats 4000000`
- `lean/Masks.lean`: `set_option maxRecDepth 32768`, `set_option maxHeartbeats 20000000`

Every module is replayed independently with `lake env leanchecker -v` and depends only on `{Classical.choice, Quot.sound, propext}`.

## Reproduction

Requirements: Python 3.12+ (stdlib only), g++ with C++17 support, and Lean 4.36.0 (`elan` toolchain `leanprover/lean4:v4.36.0`).

```bash
python3 -IB verify_all.py
```

The script checks source hygiene and import order, enumerates 0..4,096 and validates `data/exceptions_29.json`, verifies the 2^23 absolute bitset (`7,864,320` primitive cores), runs a 48 x 13 constructive CRT check, compiles and compares both C++17 enumerators through `65,536`, cold-compiles all 14 Lean modules with `#print axioms` and `Contract.lean`, replays every module through `lake env leanchecker -v`, and verifies all 8 destructive negative controls (4 Python data mutations + 4 Lean kernel refutations).
