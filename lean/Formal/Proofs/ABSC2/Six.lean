import Formal.Problems.AutomataBoundedSingleCycle
import Formal.Proofs.ABSC2.Common
import Formal.Proofs.ABSC.Basic


namespace Formal.Proofs.OddBoundedAutomata
open Formal.Problems.AutomataBoundedSingleCycle
open Equiv Equiv.Perm Finset
open scoped Classical
noncomputable section

namespace Six

/-- The orbit and its inverse position table, with the low bit first. -/
def orbit (k : Fin 64) : State 6 :=
  let a : List ℕ :=
    [0, 16, 18, 25, 3, 49, 58, 55, 45, 61, 43, 38, 11, 32, 24, 2,
   17, 50, 19, 59, 60, 10, 33, 56, 30, 44, 28, 6, 21, 54, 7, 53,
   46, 62, 34, 27, 42, 47, 23, 63, 9, 1, 48, 26, 41, 13, 37, 40,
   12, 4, 20, 22, 29, 39, 35, 51, 57, 31, 15, 5, 52, 14, 36, 8]
  fun i => (a.getD k.val 0).testBit i.val

def rank (x : State 6) : ℕ :=
  let pos : List ℕ :=
    [0, 41, 15, 4, 49, 59, 27, 30, 63, 40, 21, 12, 48, 45, 61, 58,
   1, 16, 2, 18, 50, 28, 51, 38, 14, 3, 43, 35, 26, 52, 24, 57,
   13, 22, 34, 54, 62, 46, 11, 53, 47, 44, 36, 10, 25, 8, 32, 37,
   42, 5, 17, 55, 60, 31, 29, 7, 23, 56, 6, 19, 20, 9, 33, 39]
  pos.getD ((x 0).toNat + 2*(x 1).toNat + 4*(x 2).toNat +
    8*(x 3).toNat + 16*(x 4).toNat + 32*(x 5).toNat) 0

theorem rank_orbit : ∀ k : Fin 64, rank (orbit k) = k.val := by decide

def tour : Fin 64 ≃ State 6 :=
  Equiv.ofBijective orbit ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by
    intro i j h
    exact Fin.ext (by rw [← rank_orbit, ← rank_orbit j,h]), by simp [State]⟩)

/-- Three copies of the positive-weight cell table, followed by the output
rewiring and the complement in position four of the six-bit certificate. -/
def step (x : State 6) (i : Fin 6) : Bool :=
  let a := (x 0).toNat + 2*(x 1).toNat
  let b := (x 2).toNat + 2*(x 3).toNat
  let c := (x 4).toNat + 2*(x 5).toNat
  let r := fun u v => ([0,1,2,3,0,1,2,3,0,2,3,1,0,3,1,2] : List ℕ).getD (u + 4*v) 0
  match i.val with
  | 0 => (r a b).testBit 1
  | 1 => (r c a).testBit 0
  | 2 => (r b c).testBit 0
  | 3 => (r c a).testBit 1
  | 4 => !(r b c).testBit 1
  | _ => (r a b).testBit 0

set_option maxHeartbeats 2000000 in
theorem cycle_check : ∀ (k : Fin 64) (i : Fin 6), step (orbit k) i = orbit (k+1) i := by
  decide

def P : Perm (State 6) := transport tour.symm (Equiv.addRight 1)

theorem next (k : Fin 64) : P (orbit k) = orbit (k+1) := by
  change tour (tour.symm (tour k) + 1) = tour (k+1)
  rw [tour.symm_apply_apply]

open scoped Fin.CommRing in
theorem hamiltonian : IsHamiltonian P := by
  refine ⟨orbit 0, fun y => ?_⟩
  obtain ⟨k,rfl⟩ := tour.surjective y
  have h (m : ℕ) : (P ^ m) (orbit 0) = orbit (Nat.cast m) := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ', Perm.mul_apply, ih, next, Nat.cast_succ]
  exact ⟨k.val, (h k.val).trans (congrArg orbit (by simp))⟩

def deps (i : Fin 6) := univ.filter fun j : Fin 6 =>
  ∃ k : Fin 64, step (Function.update (orbit k) j (!(orbit k j))) i ≠ step (orbit k) i

set_option maxHeartbeats 4000000 in
theorem degrees : ∀ i, (deps i).card = 4 := by decide


theorem degree (i : Fin 6) : inDeg P i = 4 := by
  have hP (x : State 6) : P x = step x := by
    obtain ⟨k,rfl⟩ := tour.surjective x
    exact (next k).trans (funext (cycle_check k)).symm
  have h : inputs P i = deps i := by
    ext j
    rw [mem_inputs, deps, mem_filter, and_iff_right (mem_univ _)]
    unfold Formal.Problems.AutomataBoundedSingleCycle.DependsOn
    simp only [hP]
    constructor
    · rintro ⟨x,hx⟩
      obtain ⟨k,rfl⟩ := tour.surjective x
      exact ⟨k,hx⟩
    · rintro ⟨k,hk⟩
      exact ⟨orbit k,hk⟩
  exact (congrArg Finset.card h).trans (degrees i)

end Six

theorem even_n_deg4_odd_ham_6 :
    ∃ F : Perm (State 6), (∀ i, inDeg F i = 4) ∧ sign F = -1 ∧ IsHamiltonian F :=
  ⟨Six.P, Six.degree, ABSC.sign_eq_neg_one_of_isHamiltonian (by decide) _ Six.hamiltonian,
    Six.hamiltonian⟩

end
end Formal.Proofs.OddBoundedAutomata
