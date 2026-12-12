# Lean 4 formalization

This folder contains a standalone Lean 4 (version 4.36.0) + Mathlib (tag `v4.36.0`) formalization of the four main general-$n$ theorems plus the explicit six-bit degree-4 Hamiltonian witness.

All theorems directly import the definitions (`State`, `DependsOn`, `inDeg`, `IsHamiltonian` — self-loops counted) from `Formal/Problems/AutomataBoundedSingleCycle.lean` and sign helper lemmas from `Formal/Proofs/ABSC/Basic.lean`.

## Modules

| Module (`Formal.Proofs.*`) | Lines | Contents |
|---|---:|---|
| `ABSC2.Common` | 62 | Essential inputs, row agreement, transport |
| `ABSC2.Ring` | 97 | Weighted $\mathbb{F}_3$-ring cell elimination and sign |
| `ABSC2.Degrees` | 178 | Exact in-degree 4 (even $n$) and controlled $\le 5$ (odd $n$) |
| `ABSC2.Clock` | 187 | Autonomous skew-product factorization and $s \le (d-2)b$ |
| `ABSC2.Independent` | 99 | Co-input graph and Turán independent set bound |
| `ABSC2.Fourier` | 164 | Integer Walsh sums, pullbacks, nonconstant support count `K` |
| `ABSC2.Phase` | 161 | Affine restriction, odd-carry face, exponential Walsh bound |
| `ABSC2.Six` | 106 | Six-bit degree-4 Hamiltonian witness (kernel reduction) |
| `OddBoundedAutomata` | 35 | Conjunction `Paper5Statement` and top-level theorem `main` |
| **Total (new modules)** | **1,089** | **Nine modules** |

*(In addition, the standalone package includes the imported `Formal/Problems/AutomataBoundedSingleCycle.lean` (55 lines) and `Formal/Proofs/ABSC/Basic.lean` (617 lines).)*

## Build and axiom check

```sh
cd lean
lake exe cache get     # download prebuilt Mathlib
lake build Formal.Proofs.OddBoundedAutomata
```

Check axioms:

```lean
import Formal.Proofs.OddBoundedAutomata
#print axioms Formal.Proofs.OddBoundedAutomata.main
#print axioms Formal.Proofs.OddBoundedAutomata.even_n_deg4_odd_ham_6
-- Both depend only on: [propext, Classical.choice, Quot.sound]
```

Zero `sorry`, zero `admit`, zero `native_decide`, and zero custom axioms are used.
