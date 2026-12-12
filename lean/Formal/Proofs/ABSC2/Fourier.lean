import Formal.Problems.AutomataBoundedSingleCycle


namespace Formal.Proofs.OddBoundedAutomata
open Formal.Problems.AutomataBoundedSingleCycle
open Equiv Equiv.Perm Finset
open scoped Classical
noncomputable section

namespace Walsh

variable {ι : Type}

def bit (b : Bool) : ℤ := if b then -1 else 1

def chi (S : Finset ι) (x : ι → Bool) := ∏ i ∈ S, bit (x i)

def flip [DecidableEq ι] (j : ι) : Perm (ι → Bool) where
  toFun x := Function.update x j (!x j)
  invFun x := Function.update x j (!x j)
  left_inv x := by simp
  right_inv x := by simp

variable [DecidableEq ι] [Fintype ι]

def coeff (A : (ι → Bool) → ℤ) (S : Finset ι) := ∑ x, A x * chi S x

def spectrum (A : (ι → Bool) → ℤ) :=
  univ.filter fun S => S ≠ ∅ ∧ coeff A S ≠ 0

omit [DecidableEq ι] in
theorem kernel (x y : ι → Bool) :
    ∑ S : Finset ι, chi S x * chi S y =
      if x = y then (2 : ℤ)^Fintype.card ι else 0 := by
  simp only [chi, ← prod_mul_distrib, ← powerset_univ (α := ι), ← prod_one_add]
  split
  next h =>
    subst y
    have hb (i : ι) : 1 + bit (x i) * bit (x i) = 2 := by cases x i <;> rfl
    simp [hb]
  next h =>
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    apply prod_eq_zero (mem_univ i)
    revert hi
    cases x i <;> cases y i <;> decide

/-- Integer inversion with the normalization factor kept on the left. -/
theorem inversion (A : (ι → Bool) → ℤ) (x : ι → Bool) :
    2^Fintype.card ι * A x = ∑ S, coeff A S * chi S x := by
  unfold coeff
  simp_rw [sum_mul, mul_assoc]
  rw [sum_comm]
  simp_rw [← mul_sum, kernel]
  simp [mul_comm]

omit [Fintype ι] in
theorem chi_flip (j : ι) (S : Finset ι) (x : ι → Bool) :
    chi S (flip j x) = (if j ∈ S then -1 else 1) * chi S x := by
  unfold chi
  by_cases hj : j ∈ S
  · rw [← mul_prod_erase _ _ hj, ← mul_prod_erase S (fun i => bit (x i)) hj]
    have eq : ∏ i ∈ S.erase j, bit (flip j x i) = ∏ i ∈ S.erase j, bit (x i) := by
      apply prod_congr rfl
      intro i hi
      change bit (Function.update x j _ i) = _
      rw [Function.update_of_ne (mem_erase.mp hi).1]
    rw [eq, show flip j x j = !x j from Function.update_self ..]
    cases x j <;> simp [hj, bit]
  · rw [ite_eq_right hj, one_mul]
    apply prod_congr rfl
    intro i hi
    change bit (Function.update x j _ i) = _
    rw [Function.update_of_ne (show i ≠ j by rintro rfl; contradiction)]

theorem eigen (g : (ι → Bool) → ℤ) (S : Finset ι) (h : coeff g S ≠ 0)
    (j : ι) (c : ℤ) (hc : ∀ x, g (flip j x) = c * g x) :
    c * (if j ∈ S then -1 else 1) = 1 := by
  apply mul_right_cancel₀ h
  rw [one_mul]
  unfold coeff
  conv_rhs => rw [← Equiv.sum_comp (flip j) (fun x => g x * chi S x)]
  rw [mul_sum]
  apply sum_congr rfl
  intro x _
  rw [hc, chi_flip]
  ring

theorem constant_zero (S : Finset ι) (hs : S ≠ ∅) (a : ℤ) :
    coeff (fun _ => a) S = 0 := by
  obtain ⟨j,hj⟩ := nonempty_iff_ne_empty.mpr hs
  by_contra h
  have := eigen _ _ h j 1 (by simp)
  norm_num [hj] at this

theorem sparse (g : (ι → Bool) → ℤ)
    (hg : ∀ j, ∃ c, ∀ x, g (flip j x) = c * g x) : (spectrum g).card ≤ 1 := by
  apply card_le_one_iff.mpr
  intro S T hs ht
  ext j
  obtain ⟨c,hc⟩ := hg j
  have a := eigen g S (mem_filter.mp hs).2.2 j c hc
  have b := eigen g T (mem_filter.mp ht).2.2 j c hc
  by_cases h : j ∈ S <;> by_cases k : j ∈ T <;> simp_all


variable {κ : Type} [DecidableEq κ] [Fintype κ]

/-- Every output sign is an eigenfunction of each input flip. -/
def AffineBits (f : (ι → Bool) → (κ → Bool)) : Prop :=
  ∀ i j, ∃ c : ℤ, ∀ x, bit (f (flip j x) i) = c * bit (f x i)

omit [DecidableEq κ] [Fintype κ] in
theorem pull_chi (f : (ι → Bool) → (κ → Bool)) (hf : AffineBits f) (T : Finset κ) :
    (spectrum (chi T ∘ f)).card ≤ 1 := by
  apply sparse
  intro j
  choose c hc using fun i => hf i j
  refine ⟨∏ i ∈ T, c i, fun x => ?_⟩
  simp only [Function.comp_apply, chi, hc, prod_mul_distrib]

theorem pull_coeff (A : (κ → Bool) → ℤ) (f : (ι → Bool) → (κ → Bool)) (S : Finset ι) :
    2^Fintype.card κ * coeff (A ∘ f) S = ∑ T, coeff A T * coeff (chi T ∘ f) S := by
  unfold coeff
  rw [mul_sum]
  simp only [Function.comp_apply]
  conv_lhs =>
    enter [2, x]
    rw [← mul_assoc, inversion, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro T _
  rw [mul_sum]
  apply sum_congr rfl
  intro x _
  rw [mul_assoc]
  rfl

theorem pull_bound (A : (κ → Bool) → ℤ) (f : (ι → Bool) → (κ → Bool)) (hf : AffineBits f) :
    (spectrum (A ∘ f)).card ≤ (spectrum A).card := by
  have sub : spectrum (A ∘ f) ⊆
      (spectrum A).biUnion (fun T => spectrum (chi T ∘ f)) := by
    intro S hS
    obtain ⟨hs,hn⟩ := (mem_filter.mp hS).2
    have he := mul_ne_zero (show (2 : ℤ)^Fintype.card κ ≠ 0 by positivity) hn
    rw [pull_coeff] at he
    obtain ⟨T,_,ht⟩ := exists_ne_zero_of_sum_ne_zero he
    obtain ⟨ha,hc⟩ := mul_ne_zero_iff.mp ht
    have ht' : T ≠ ∅ := by
      rintro rfl
      apply hc
      simpa [Function.comp_def, chi] using constant_zero S hs 1
    exact mem_biUnion.mpr ⟨T,mem_filter.mpr ⟨mem_univ _,ht',ha⟩,
      mem_filter.mpr ⟨mem_univ _,hs,hc⟩⟩
  simpa using (card_le_card sub).trans
    (card_biUnion_le_card_mul _ _ 1 (fun T _ => pull_chi f hf T))

end Walsh

/-- Number of nonzero integer Walsh sums indexed by nonempty subsets. -/
def K {n : ℕ} (A : State n → ℤ) := (Walsh.spectrum A).card


end
end Formal.Proofs.OddBoundedAutomata
