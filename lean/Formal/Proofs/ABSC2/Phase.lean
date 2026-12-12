import Formal.Problems.AutomataBoundedSingleCycle
import Formal.Proofs.ABSC2.Independent
import Formal.Proofs.ABSC2.Fourier


namespace Formal.Proofs.OddBoundedAutomata
open Formal.Problems.AutomataBoundedSingleCycle
open Equiv Equiv.Perm Finset
open scoped Classical
noncomputable section

namespace Walsh

variable {n : ℕ} {S : Finset (Fin n)}

abbrev Fixed (S : Finset (Fin n)) := {j : Fin n // j ∉ S} → Bool

def splitCube (S : Finset (Fin n)) : State n ≃ (S → Bool) × Fixed S :=
  piEquivPiSubtypeProd (fun j => j ∈ S) (fun _ => Bool)

def face (z : Fixed S) (x : S → Bool) : State n := (splitCube S).symm (x,z)

theorem free_bit (z : Fixed S) (x : S → Bool) (j : S) : face z x j = x j :=
  congrArg (fun p => p.1 j) ((splitCube S).apply_symm_apply (x,z))

theorem fixed_bit (z : Fixed S) (x : S → Bool) (j : Fin n) (hj : j ∉ S) :
    face z x j = z ⟨j,hj⟩ :=
  congrArg (fun p => p.2 ⟨j,hj⟩) ((splitCube S).apply_symm_apply (x,z))

/-- The change in a unary Boolean table under a flip has constant sign. -/
theorem unary {ι : Type} [DecidableEq ι] (g : (ι → Bool) → Bool) (j : ι)
    (hg : ∀ x y, x j = y j → g x = g y) :
    ∃ c : ℤ, ∀ x, bit (g (flip j x)) = c * bit (g x) := by
  let t := fun a : Bool => g (fun _ => a)
  have ht (x) : g x = t (x j) := hg x _ rfl
  refine ⟨bit (t true) * bit (t false), fun x => ?_⟩
  rw [ht (flip j x), ht x, show flip j x j = !x j from Function.update_self ..]
  cases x j <;> cases a : t true <;> cases b : t false <;> simp [bit, a, b]

theorem face_affine (z : Fixed S) : AffineBits (face z) := by
  intro i j
  by_cases h : i = j.val
  · subst i
    exact unary (fun x => face z x j) j (fun x y he => by simpa only [free_bit] using he)
  refine ⟨1, fun x => ?_⟩
  rw [one_mul]
  by_cases hi : i ∈ S
  · let k : S := ⟨i,hi⟩
    have hk : k ≠ j := fun e => h (congrArg Subtype.val e)
    rw [free_bit z _ k, free_bit z x k]
    change bit (Function.update x j _ k) = _
    rw [Function.update_of_ne hk]
  rw [fixed_bit _ _ _ hi, fixed_bit _ _ _ hi]

theorem image_affine (F : State n → State n) (z : Fixed S)
    (hs : ∀ i, (S ∩ inputs F i).card ≤ 1) : AffineBits (F ∘ face z) := by
  intro i j
  by_cases hj : j.val ∈ inputs F i
  · apply unary (fun x => F (face z x) i) j
    intro x y h
    apply row_agree
    intro k hk
    by_cases he : k ∈ S
    · have eq := card_le_one_iff.mp (hs i) (mem_inter.mpr ⟨he,hk⟩)
        (mem_inter.mpr ⟨j.property,hj⟩)
      rw [eq, free_bit, free_bit, h]
    rw [fixed_bit _ _ _ he, fixed_bit _ _ _ he]
  refine ⟨1, fun x => ?_⟩
  rw [one_mul]
  congr 1
  apply row_agree
  intro k hk
  by_cases he : k ∈ S
  · let l : S := ⟨k,he⟩
    have hl : l ≠ j := fun e => hj ((congrArg Subtype.val e : k = j.val) ▸ hk)
    rw [free_bit z _ l, free_bit z x l]
    exact Function.update_of_ne hl _ _
  rw [fixed_bit _ _ _ he, fixed_bit _ _ _ he]

theorem odd_face (S : Finset (Fin n)) (C : State n → ℤ) (h : Odd (∑ x, C x)) :
    ∃ z : Fixed S, Odd (∑ x, C (face z x)) := by
  rw [← Equiv.sum_comp (splitCube S).symm C, Fintype.sum_prod_type, sum_comm] at h
  by_contra! hn
  apply (Int.not_even_iff_odd.mpr h)
  apply even_sum
  intro z _
  exact hn z

theorem odd_coeff {ι : Type} [DecidableEq ι] [Fintype ι] (g : (ι → Bool) → ℤ)
    (ho : Odd (∑ x, g x)) (T : Finset ι) : coeff g T ≠ 0 := by
  have he : coeff g T ≡ ∑ x, g x [ZMOD 2] := by
    apply Int.ModEq.sum
    intro x _
    have hc : chi T x ≡ 1 [ZMOD 2] := by
      have h : chi T x ≡ ∏ _i ∈ T, (1 : ℤ) [ZMOD 2] := by
        apply Int.ModEq.prod
        intro i _
        cases x i <;> decide
      simpa using h
    simpa using (Int.ModEq.refl (g x)).mul hc
  have := he.eq.trans (Int.odd_iff.mp ho)
  omega

theorem carry_sum (F : Perm (State n)) (A C : State n → ℤ) (a : ℤ)
    (hc : ∀ x, A (F x) - A x - a = 2^n * C x) : ∑ x, C x = -a := by
  have h := sum_congr (s₁ := univ) rfl (fun x _ => hc x)
  rw [sum_sub_distrib, sum_sub_distrib, Equiv.sum_comp F A, sub_self, zero_sub,
    sum_const, card_univ, ← mul_sum] at h
  apply mul_left_cancel₀ (show (2 : ℤ)^n ≠ 0 by positivity)
  simpa [State, nsmul_eq_mul] using h.symm


theorem face_bound (F : Perm (State n)) (A C : State n → ℤ) (a : ℤ)
    (hc : ∀ x, A (F x) - A x - a = 2^n * C x)
    (z : Fixed S) (ho : Odd (∑ x, C (face z x)))
    (hs : ∀ i, (S ∩ inputs F i).card ≤ 1) : 2^S.card - 1 ≤ 2 * K A := by
  let f := face z
  let g := F ∘ f
  have sub : (univ : Finset (Finset S)).erase ∅ ⊆
      spectrum (A ∘ g) ∪ spectrum (A ∘ f) := by
    intro T ht
    have hne := (mem_erase.mp ht).1
    have nz := mul_ne_zero (show (2 : ℤ)^n ≠ 0 by positivity) (odd_coeff (C ∘ f) ho T)
    have he : coeff (A ∘ g) T - coeff (A ∘ f) T - coeff (fun _ => a) T =
        2^n * coeff (C ∘ f) T := by
      unfold coeff
      rw [← sum_sub_distrib, ← sum_sub_distrib, mul_sum]
      apply sum_congr rfl
      intro x _
      simp only [Function.comp_apply, g, ← sub_mul, hc, mul_assoc]
    rw [constant_zero T hne] at he
    rw [mem_union]
    by_cases h : coeff (A ∘ g) T = 0
    · right
      exact mem_filter.mpr ⟨mem_univ _, hne, fun h' => nz (by rw [← he,h,h']; ring)⟩
    · left
      exact mem_filter.mpr ⟨mem_univ _, hne, h⟩
  have h := ((card_le_card sub).trans (card_union_le _ _)).trans
    (Nat.add_le_add (pull_bound A g (image_affine F z hs)) (pull_bound A f (face_affine z)))
  rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_finset, Fintype.card_coe] at h
  rw [two_mul]
  exact h

end Walsh

/-- A bounded-degree update and an integer phase of odd step force exponentially
many nonconstant Walsh terms on a sufficiently large face. -/
theorem walsh_sparsity_lower_bound (n d : ℕ) (hn : 1 ≤ n) (_hd : 1 ≤ d)
    (F : Perm (State n)) (_hh : IsHamiltonian F) (hdeg : ∀ i, inDeg F i ≤ d)
    (a : ℤ) (ha : Odd a) (A : State n → ℤ)
    (hphase : ∀ x, (2^n : ℤ) ∣ A (F x) - A x - a) :
    ∃ s : ℕ, n ≤ s * (1 + d * (d-1)) ∧ 2^s - 1 ≤ 2 * K A := by
  obtain ⟨S,hsize,hs⟩ := Walsh.independent hn F hdeg
  choose C hc using hphase
  have ho : Odd (∑ x, C x) := by rw [Walsh.carry_sum F A C a hc]; exact ha.neg
  obtain ⟨z,hz⟩ := Walsh.odd_face S C ho
  exact ⟨S.card,hsize,Walsh.face_bound F A C a hc z hz hs⟩


end
end Formal.Proofs.OddBoundedAutomata
