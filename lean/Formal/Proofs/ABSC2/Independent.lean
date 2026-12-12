import Formal.Problems.AutomataBoundedSingleCycle
import Formal.Proofs.ABSC2.Common


namespace Formal.Proofs.OddBoundedAutomata
open Formal.Problems.AutomataBoundedSingleCycle
open Equiv Equiv.Perm Finset
open scoped Classical
noncomputable section

namespace Walsh
open SimpleGraph

variable {n d : ℕ}

/-- Complement of the co-input graph. A clique is a set of free variables. -/
def compatible (F : State n → State n) : SimpleGraph (Fin n) where
  Adj j k := j ≠ k ∧ ∀ i, j ∈ inputs F i → k ∉ inputs F i
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun i hk hj => h.2 i hj hk⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem degree_estimate (F : State n → State n) (hd : ∀ i, inDeg F i ≤ d) :
    n^2 ≤ 2 * (compatible F).edgeFinset.card + n * (1 + d * (d-1)) := by
  let G := compatible F
  let cost (j i : Fin n) := if j ∈ inputs F i then d-1 else 0
  have each (j : Fin n) : n ≤ G.degree j + (1 + ∑ i, cost j i) := by
    let hits := univ.filter fun i => j ∈ inputs F i
    let near := hits.biUnion (fun i => (inputs F i).erase j)
    have sub : univ ⊆ G.neighborFinset j ∪ insert j near := by
      intro k _
      rw [mem_union, mem_insert]
      by_cases e : k = j
      · exact Or.inr (Or.inl e)
      by_cases h : G.Adj j k
      · exact Or.inl ((G.mem_neighborFinset _ _).mpr h)
      right; right
      change ¬ (j ≠ k ∧ ∀ i, j ∈ inputs F i → k ∉ inputs F i) at h
      have hn : ¬ ∀ i, j ∈ inputs F i → k ∉ inputs F i := fun hh => h ⟨Ne.symm e,hh⟩
      push Not at hn
      obtain ⟨i,hj,hk⟩ := hn
      exact mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hj⟩,mem_erase.mpr ⟨e,hk⟩⟩
    have ha := (card_le_card sub).trans (card_union_le _ _)
    rw [card_univ, Fintype.card_fin, card_neighborFinset_eq_degree] at ha
    have hh : near.card ≤ ∑ i, cost j i := by
      apply card_biUnion_le.trans
      unfold cost
      rw [← sum_filter]
      apply sum_le_sum
      intro i hi
      rw [card_erase_of_mem (mem_filter.mp hi).2]
      exact Nat.sub_le_sub_right (hd i) _
    have := card_insert_le j near
    omega
  have total (i : Fin n) : ∑ j, cost j i ≤ d * (d-1) := by
    unfold cost
    rw [← sum_filter, sum_const, smul_eq_mul, filter_mem_eq_inter, univ_inter]
    exact Nat.mul_le_mul_right _ (hd i)
  have h := sum_le_sum (s := univ) (fun j _ => each j)
  rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, ← sq, sum_add_distrib,
    sum_degrees_eq_twice_card_edges, sum_add_distrib, sum_comm (f := cost)] at h
  have ht := sum_le_card_nsmul univ _ _ (fun i _ => total i)
  rw [card_univ, Fintype.card_fin, smul_eq_mul] at ht
  simpa only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_add] using
    h.trans (Nat.add_le_add_left (Nat.add_le_add_left ht _) _)

theorem independent (hn : 1 ≤ n) (F : State n → State n) (hd : ∀ i, inDeg F i ≤ d) :
    ∃ S : Finset (Fin n), n ≤ S.card * (1 + d * (d-1)) ∧
      ∀ i, (S ∩ inputs F i).card ≤ 1 := by
  let G := compatible F
  let r := G.cliqueNum
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have hr : r ≠ 0 := G.cliqueNum_ne_zero_of_finite
  obtain ⟨S,hS,hcard⟩ := exists_isNClique_cliqueNum (G := G)
  refine ⟨S, ?_, ?_⟩
  · have cf : G.CliqueFree (r+1) := by
      rintro T ⟨ht,he⟩
      have h : T.card ≤ r := ht.card_le_cliqueNum
      omega
    have hu := cf.card_edgeFinset_le
    rw [Fintype.card_fin] at hu
    have up := (Nat.mul_le_mul_left (2*r) hu).trans mul_turanNumber_le
    have lo := Nat.mul_le_mul_left r (degree_estimate F hd)
    rw [hcard]
    change n ≤ r * _
    apply Nat.le_of_mul_le_mul_left _ hn
    change r * n^2 ≤ r * (2 * G.edgeFinset.card + _) at lo
    have h : r - 1 + 1 = r := by omega
    nlinarith only [up, lo, congrArg (fun a => a * n^2) h]
  · intro i
    apply card_le_one_iff.mpr
    intro j k hj hk
    by_contra e
    exact (hS (mem_inter.mp hj).1 (mem_inter.mp hk).1 e).2 i
      (mem_inter.mp hj).2 (mem_inter.mp hk).2

end Walsh

end
end Formal.Proofs.OddBoundedAutomata
