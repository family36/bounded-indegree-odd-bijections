import Formal.Problems.AutomataBoundedSingleCycle
import Formal.Proofs.ABSC2.Common
import Formal.Proofs.ABSC.Basic


namespace Formal.Proofs.OddBoundedAutomata
open Formal.Problems.AutomataBoundedSingleCycle
open Equiv Equiv.Perm Finset
open scoped Classical
noncomputable section

open Formal.Proofs.ABSC

variable {s b d : ℕ}

/-- Agreement on the first s inputs forces agreement on the first s outputs. -/
def Autonomous (s b : ℕ) (F : State (s+b) → State (s+b)) : Prop :=
  ∀ x y, (∀ i : Fin s, x (i.castAdd b) = y (i.castAdd b)) →
    ∀ i : Fin s, F x (i.castAdd b) = F y (i.castAdd b)

namespace Clock

variable (F : Perm (State (s+b)))

theorem split (ha : Autonomous s b F) (hb : 2 ≤ b) :
    ∃ G : State s → Perm (State b),
      (∀ x y i, G x y i = F (Fin.append x y) (i.natAdd s)) ∧
      sign F = ∏ x, sign (G x) := by
  let e : State s × State b ≃ State (s+b) := Fin.appendEquiv s b
  let T := transport e F
  let H := fun x => (T (x, fun _ => false)).1
  let D := fun x y => (T (x,y)).2
  have first (x y) : (T (x,y)).1 = H x := by
    funext i
    exact ha (Fin.append x y) (Fin.append x (fun _ => false))
      (fun j => by simp) i
  have inj (x) : Function.Injective (D x) := by
    intro y z h
    have he := T.injective (show T (x,y) = T (x,z) from
      Prod.ext ((first x y).trans (first x z).symm) h)
    exact congrArg Prod.snd he
  have surj : Function.Surjective H := by
    intro z
    obtain ⟨⟨x,y⟩,h⟩ := T.surjective (z, fun _ => false)
    exact ⟨x, (first x y).symm.trans (congrArg Prod.fst h)⟩
  let G := fun x => Equiv.ofBijective (D x) ⟨inj x, Finite.injective_iff_surjective.mp (inj x)⟩
  let P := Equiv.ofBijective H ⟨Finite.injective_iff_surjective.mpr surj, surj⟩
  refine ⟨G, fun _ _ _ => rfl, ?_⟩
  have fac : T = prodCongrLeft (fun _ : State b => P) * prodCongrRight G := by
    ext ⟨x,y⟩ : 1
    exact Prod.ext (first x y) rfl
  have even : sign P ^ Fintype.card (State b) = 1 := by
    obtain ⟨k,rfl⟩ : ∃ k, b = k + 1 := ⟨b-1, by omega⟩
    rw [show Fintype.card (State (k+1)) = 2 * 2^k by simp [State, pow_succ'], pow_mul,
      sq, Int.units_mul_self, one_pow]
  rw [← sign_transport e F, ← show T = transport e F from rfl, fac, map_mul,
    sign_prodCongrLeft, sign_prodCongrRight, prod_const, card_univ, even, one_mul]

def data (i : Fin b) := univ.filter fun j : Fin b =>
  j.natAdd s ∈ inputs F (i.natAdd s)

def clocks (i : Fin b) := univ.filter fun j : Fin s =>
  j.castAdd b ∈ inputs F (i.natAdd s)

theorem count (i : Fin b) : (clocks F i).card + (data F i).card ≤ inDeg F (i.natAdd s) := by
  let A := (clocks F i).image (Fin.castAdd b)
  let B := (data F i).image (Fin.natAdd s)
  have dis : Disjoint A B := by
    rw [disjoint_left]
    intro k hk hk'
    obtain ⟨j,_,rfl⟩ := mem_image.mp hk
    obtain ⟨l,_,h⟩ := mem_image.mp hk'
    have he := congrArg Fin.val h
    simp at he
    omega
  have sub : A ∪ B ⊆ inputs F (i.natAdd s) := by
    intro k hk
    rcases mem_union.mp hk with hk | hk <;>
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hk <;> exact (mem_filter.mp hj).2
  have h := card_le_card sub
  rw [card_union_of_disjoint dis, card_image_of_injective _ (Fin.castAdd_injective _ _),
    card_image_of_injective _ (Fin.natAdd_injective _ _)] at h
  exact h

variable {F} (G : State s → Perm (State b))
  (hg : ∀ x y i, G x y i = F (Fin.append x y) (i.natAdd s))

include hg in
theorem agree (x z : State s) (y w : State b) (i : Fin b)
    (hc : ∀ j ∈ clocks F i, x j = z j) (hd : ∀ j ∈ data F i, y j = w j) :
    G x y i = G z w i := by
  rw [hg, hg]
  apply row_agree
  intro k
  cases k using Fin.addCases with
  | left j => intro hj; simpa using hc j (mem_filter.mpr ⟨mem_univ _, hj⟩)
  | right j => intro hj; simpa using hd j (mem_filter.mpr ⟨mem_univ _, hj⟩)

include hg in
theorem low (x z : State s) (i : Fin b) (hi : (data F i).card ≤ 1)
    (y w : State b) (he : G x y i = G x w i) : G z y i = G z w i := by
  obtain ⟨v,hv⟩ := (G x).surjective (fun _ => !(G x y i))
  have diff (u : State b) (hu : G x u i = G x y i) :
      ∃ j ∈ data F i, u j ≠ v j := by
    by_contra! hn
    have h := agree G hg x x u v i (by simp) hn
    simp [hv, hu] at h
  obtain ⟨j,hj,hy⟩ := diff y rfl
  obtain ⟨k,hk,hw⟩ := diff w he.symm
  obtain rfl := card_le_one_iff.mp hi hj hk
  apply agree G hg z z y w i (by simp)
  intro l hl
  obtain rfl := card_le_one_iff.mp hi hj hl
  exact (show ∀ a b c : Bool, a ≠ c → b ≠ c → a = b by decide) _ _ _ hy hw


theorem same_sign (hb : 2 ≤ b) (p q : Perm (State b))
    (h : ∀ i y w, p y i = p w i ↔ q y i = q w i) : sign p = sign q := by
  let e := stateEquivVec b
  let w : State b := fun _ => false
  let c := e (p w) + e (q w)
  have he : q = transport e (Equiv.addRight c) * p := by
    ext y : 1
    apply e.injective
    rw [mul_apply, transport_apply]
    funext i
    change boolToZMod2 (q y i) = boolToZMod2 (p y i) +
      (boolToZMod2 (p w i) + boolToZMod2 (q w i))
    exact (show ∀ a b c d : Bool, (a = b ↔ c = d) →
      boolToZMod2 c = boolToZMod2 a + (boolToZMod2 b + boolToZMod2 d) by decide)
        _ _ _ _ (h i y w)
  rw [he, map_mul, sign_transport, sign_addRight_vec hb, one_mul]

include hg in
theorem cover (hb : 2 ≤ b) (hs : (∏ x, sign (G x)) = -1) (j : Fin s) :
    ∃ i, 2 ≤ (data F i).card ∧ j ∈ clocks F i := by
  by_contra! hn
  let flip (x : State s) := Function.update x j (!x j)
  have hp (x) : sign (G x) = sign (G (flip x)) := by
    apply same_sign hb
    intro i y w
    by_cases hi : (data F i).card ≤ 1
    · exact ⟨low G hg _ _ _ hi _ _, low G hg _ _ _ hi _ _⟩
    have he (v) : G x v i = G (flip x) v i := by
      apply agree G hg _ _ _ _ _ _ (by simp)
      intro k hk
      have hkj : k ≠ j := by rintro rfl; exact hn i (by omega) hk
      simp [flip, hkj]
    rw [he y, he w]
  have one : (∏ x, sign (G x)) = 1 := by
    apply prod_involution (fun x _ => flip x)
    · intro x _
      rw [← hp, Int.units_mul_self]
    · intro x _ _ he
      have := congrFun he j
      simp [flip] at this
    · simp
    · intro x _
      simp [flip]
  exact absurd (one.symm.trans hs) (by decide)

end Clock

/-- Each clock bit costs a slot in a row already reading two data bits. -/
theorem skew_product_clock_bound (s b d : ℕ) (hs : 1 ≤ s) (hb : 2 ≤ b) (_hd : 2 ≤ d)
    (F : Perm (State (s+b))) (hh : IsHamiltonian F) (hdeg : ∀ i, inDeg F i ≤ d)
    (ha : Autonomous s b F) : s ≤ (d - 2) * b := by
  obtain ⟨G,hg,hp⟩ := Clock.split F ha hb
  have hsign := hp.symm.trans (sign_eq_neg_one_of_isHamiltonian (by omega) F hh)
  let rows := univ.filter fun i => 2 ≤ (Clock.data F i).card
  have sub : univ ⊆ rows.biUnion (Clock.clocks F) := by
    intro j _
    obtain ⟨i,hi,hj⟩ := Clock.cover G hg hb hsign j
    exact mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨mem_univ _, hi⟩,hj⟩
  have hrow (i) (hi : i ∈ rows) : (Clock.clocks F i).card ≤ d - 2 := by
    have h := (Clock.count F i).trans (hdeg _)
    have := (mem_filter.mp hi).2
    omega
  have h := (card_le_card sub).trans (card_biUnion_le_card_mul _ _ _ hrow)
  have hr : rows.card ≤ b := by simpa using card_le_univ rows
  rw [card_univ, Fintype.card_fin] at h
  rw [mul_comm]
  exact h.trans (Nat.mul_le_mul_right _ hr)


end
end Formal.Proofs.OddBoundedAutomata
