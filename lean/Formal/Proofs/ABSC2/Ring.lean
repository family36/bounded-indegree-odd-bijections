import Formal.Problems.AutomataBoundedSingleCycle
import Formal.Proofs.ABSC2.Common


namespace Formal.Proofs.OddBoundedAutomata
open Formal.Problems.AutomataBoundedSingleCycle
open Equiv Equiv.Perm Finset
open scoped Classical
noncomputable section

namespace Ring

/-- The isolated zero symbol and the three live symbols. -/
abbrev Cell := Option (Fin 3)
abbrev Word (m : ℕ) := Fin m → Cell

def trit (x : Cell) : Fin 3 := x.getD 0

def shift (c : Fin 3) : Perm Cell :=
  (Equiv.addRight c).optionCongr

theorem sign_shift (c : Fin 3) : sign (shift c) = 1 := by
  have h : shift c * shift c * shift c = 1 := by
    ext x : 1
    revert x c
    decide
  have he := congrArg sign h
  rw [map_mul, map_mul, map_one, Int.units_mul_self, one_mul] at he
  exact he

def feedback (b : Bool) (x : Cell) : Fin 3 := if b then trit x else 0

def closeCell (b : Bool) (c : Fin 3) : Perm Cell :=
  shift c * (if b then Equiv.swap (some 1 : Cell) (some 2) else 1)

theorem closeCell_apply : ∀ (b : Bool) (c : Fin 3) (x : Cell),
    closeCell b c x = shift (c + feedback b x) x := by decide

theorem closeCell_sign (b : Bool) (c : Fin 3) :
    sign (closeCell b c) = if b then -1 else 1 := by
  cases b <;> simp [closeCell, sign_shift, sign_swap (show (some 1 : Cell) ≠ some 2 by decide)]

/-- Eliminating the first cell cuts the feedback precisely on its zero fiber. -/
theorem eliminate : ∀ (b : Bool) (c : Fin 3) (x y : Cell),
    let z := shift (-trit y) x
    (c + feedback b z) + feedback (b && z.isSome) y = c + feedback b x := by
  decide

def splitWord (m : ℕ) : Word (m+1) ≃ Cell × Word m :=
  (Fin.consEquiv (fun _ : Fin (m+1) => Cell)).symm

/-- Each interior weight is -1. The closing weight is +1 when enabled.
The extra offset is the constant left by eliminating a prefix. -/
theorem ringExists (m : ℕ) (b : Bool) (c : Fin 3) :
    ∃ P : Perm (Word (m+1)),
      sign P = (if b then -1 else 1) ∧
      (∀ (x : Word (m+1)) (i : Fin m),
        P x i.castSucc = shift (-trit (x i.succ)) (x i.castSucc)) ∧
      (∀ x, P x (Fin.last m) = shift (c + feedback b (x 0)) (x (Fin.last m))) := by
  induction m generalizing b c with
  | zero =>
    let e : Word 1 ≃ Cell :=
      ⟨fun x => x 0, fun a _ => a, fun x => by funext i; fin_cases i; rfl, fun _ => rfl⟩
    refine ⟨transport e (closeCell b c), by rw [sign_transport, closeCell_sign],
      fun _ i => Fin.elim0 i, fun x => ?_⟩
    exact (transport_apply e (closeCell b c) x).trans (closeCell_apply b c (x 0))
  | succ m ih =>
    choose Q hQ hstep hlast using fun z : Cell =>
      ih (b && z.isSome) (c + feedback b z)
    let L (y : Word (m+1)) := shift (-trit (y 0))
    let e := splitWord (m+1)
    let P := transport e (prodCongrRight Q * prodCongrLeft L)
    let z (x : Word (m+2)) := shift (-trit (x (Fin.succ 0))) (x 0)
    have he (x : Word (m+2)) : e (P x) = (z x, Q (z x) (Fin.tail x)) :=
      transport_apply e _ x
    have ht (x : Word (m+2)) (i : Fin (m+1)) :
        P x i.succ = Q (z x) (Fin.tail x) i := congrArg (fun p => p.2 i) (he x)
    refine ⟨P, ?_, ?_, ?_⟩
    · unfold P
      rw [sign_transport, map_mul, sign_prodCongrRight, sign_prodCongrLeft]
      simp only [hQ, L, sign_shift, prod_const_one, mul_one]
      rw [Fintype.prod_option]
      cases b <;> norm_num [Fin.prod_univ_succ]
    · intro x i
      cases i using Fin.cases with
      | zero => exact congrArg Prod.fst (he x)
      | succ i => exact (ht x i.castSucc).trans (hstep (z x) (Fin.tail x) i)
    · intro x
      refine (ht x (Fin.last m)).trans ((hlast (z x) (Fin.tail x)).trans ?_)
      change shift (_ + feedback _ (x (Fin.succ 0))) (x (Fin.last (m+1))) = _
      rw [show c + feedback b (z x) + feedback (b && (z x).isSome) (x (Fin.succ 0)) =
        c + feedback b (x 0) from eliminate b c _ _]

end Ring

end
end Formal.Proofs.OddBoundedAutomata
