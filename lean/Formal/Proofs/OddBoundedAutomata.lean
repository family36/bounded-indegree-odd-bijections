import Formal.Problems.AutomataBoundedSingleCycle
import Formal.Proofs.ABSC2.Degrees
import Formal.Proofs.ABSC2.Clock
import Formal.Proofs.ABSC2.Phase
import Formal.Proofs.ABSC2.Six

/-!
# Odd bounded-degree Boolean automata

The four general statements from Rounds 1 and 2. The explicit six-bit
certificate is available separately as `even_n_deg4_odd_ham_6`.
-/

namespace Formal.Proofs.OddBoundedAutomata
open Formal.Problems.AutomataBoundedSingleCycle
open Equiv Equiv.Perm

def Paper5Statement : Prop :=
  (∀ m : ℕ, 2 ≤ m →
    ∃ F : Perm (State (2*m)), (∀ i, inDeg F i = 4) ∧ sign F = -1) ∧
  (∀ m : ℕ, 2 ≤ m →
    ∃ F : Perm (State (2*m+1)), (∀ i, inDeg F i ≤ 5) ∧ sign F = -1) ∧
  (∀ s b d : ℕ, 1 ≤ s → 2 ≤ b → 2 ≤ d →
    ∀ F : Perm (State (s+b)), IsHamiltonian F → (∀ i, inDeg F i ≤ d) →
      Autonomous s b F → s ≤ (d - 2) * b) ∧
  (∀ n d : ℕ, 1 ≤ n → 1 ≤ d →
    ∀ F : Perm (State n), IsHamiltonian F → (∀ i, inDeg F i ≤ d) →
    ∀ a : ℤ, Odd a → ∀ A : State n → ℤ,
      (∀ x, (2^n : ℤ) ∣ A (F x) - A x - a) →
      ∃ s : ℕ, n ≤ s * (1 + d * (d-1)) ∧ 2^s - 1 ≤ 2 * K A)

theorem main : Paper5Statement :=
  ⟨even_n_deg4_odd, odd_n_deg5_odd, skew_product_clock_bound, walsh_sparsity_lower_bound⟩

end Formal.Proofs.OddBoundedAutomata
