import Formal.Problems.AutomataBoundedSingleCycle

namespace Formal.Proofs.OddBoundedAutomata
open Formal.Problems.AutomataBoundedSingleCycle
open Equiv Equiv.Perm Finset
open scoped Classical
noncomputable section

variable {n : ℕ}

/-- The essential inputs of a row, with the diagonal included. -/
def inputs (F : State n → State n) (i : Fin n) : Finset (Fin n) :=
  univ.filter (DependsOn F i)

@[simp] theorem mem_inputs {F : State n → State n} {i j : Fin n} :
    j ∈ inputs F i ↔ DependsOn F i j := by simp [inputs]

theorem row_agree (F : State n → State n) (i : Fin n) (x y : State n)
    (h : ∀ j ∈ inputs F i, x j = y j) : F x i = F y i := by
  suffices ∀ S : Finset (Fin n), ∀ z : State n,
      (∀ j ∈ inputs F i, z j = y j) → (∀ j ∉ S, z j = y j) → F z i = F y i from
    this univ x h (by simp)
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro z _ hz
    rw [show z = y from funext fun j => hz j (by simp)]
  | @insert k S _ ih =>
    intro z he hz
    by_cases hk : z k = y k
    · apply ih z he
      intro j hj
      by_cases hjk : j = k
      · rwa [hjk]
      exact hz j (by simp [hj, hjk])
    have hn : ¬ DependsOn F i k := fun hd => hk (he k (mem_inputs.mpr hd))
    have hf : (!z k) = y k := by revert hk; cases z k <;> cases y k <;> decide
    rw [← show F (Function.update z k (!z k)) i = F z i from
      not_ne_iff.mp (fun hne => hn ⟨z, hne⟩)]
    apply ih
    · intro j hj
      by_cases hjk : j = k
      · simp [hjk, hf]
      simp [hjk, he j hj]
    · intro j hj
      by_cases hjk : j = k
      · simp [hjk, hf]
      simp [hjk, hz j (by simp [hj, hjk])]

/-- Conjugate a permutation to a new representation. -/
def transport {α β : Type} (e : α ≃ β) (p : Perm β) : Perm α :=
  e.symm.permCongr p

theorem transport_apply {α β : Type} (e : α ≃ β) (p : Perm β) (x : α) :
    e (transport e p x) = p (e x) := e.apply_symm_apply _

@[simp] theorem sign_transport {α β : Type} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (e : α ≃ β) (p : Perm β) :
    sign (transport e p) = sign p := sign_permCongr _ _

end
end Formal.Proofs.OddBoundedAutomata
