# Code and verification logs

Tested with Python 3.13.15 (standard library only for all standalone checkers; NumPy 2.5.5 for `phase.py` and the second replay; NumPy + Numba 0.68.1 for the search replay in `ring_witnesses/`).

## 1. `ring_witnesses/` — Weighted $\mathbb{F}_3$-ring and Hamiltonian witnesses ($4 \le n \le 18$)

```sh
cd code/ring_witnesses
python -B six.py            # Standalone 6-bit degree-4 single 64-cycle check (stdlib only)
python -B verify_extend.py  # Raw-definition check of all 15 witnesses n = 4..18 (stdlib only)
python -B audit.py          # Exhaustive determinant/sign audit through 5 cells (stdlib only)
python -B replay.py         # Full replay of all 8 archived logs (requires NumPy + Numba)
```

## 2. `obstructions/` — Walsh decoder checks, skew-product / finite-field checks, and short-orbit certificates

```sh
cd code/obstructions
python -B check_periods.py  # Independent stdlib verifier of 6,532 short-orbit certificates in periods.json
python -B phase.py          # Walsh sparsity and algebraic degree checks on n = 4..18 witnesses (NumPy)
python -B replay.py         # Full replay of all 7 archived logs + JSON regeneration (NumPy)
```

## 3. `odd_terminal/` — Restricted odd-dimension terminal block audits

```sh
cd code/odd_terminal
python -B verify_odd_deg4.py  # Independent check of Bridoux's 5-bit degree-4 witness (stdlib only)
python -B audit_blocks.py     # 3-bit and split 5-bit terminal exhaustive search (stdlib only)
python -B audit_fibers.py     # 2-selector 5-bit odd-partition search (stdlib only)
```
