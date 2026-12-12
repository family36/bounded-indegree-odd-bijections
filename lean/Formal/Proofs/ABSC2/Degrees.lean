import Formal.Problems.AutomataBoundedSingleCycle
import Formal.Proofs.ABSC2.Ring


namespace Formal.Proofs.OddBoundedAutomata
open Formal.Problems.AutomataBoundedSingleCycle
open Equiv Equiv.Perm Finset
open scoped Classical
noncomputable section

namespace Ring

def code : (Bool → Bool) ≃ Cell where
  toFun x := match x false, x true with
    | false, false => none
    | true, false => some 0
    | false, true => some 1
    | true, true => some 2
  invFun a h := if h then decide (a = some 1 ∨ a = some 2)
    else decide (a = some 0 ∨ a = some 2)
  left_inv := by
    intro x
    funext i
    cases i <;> cases h : x true <;> cases k : x false <;> simp [h, k]
  right_inv := by intro a; revert a; decide

abbrev Tap := Bool × Bool

def rule (plus gate high : Bool) (v : Tap → Bool) : Bool :=
  let x := code (fun h => v (false, h))
  let y := code (fun h => v (true, h))
  code.symm (shift (if plus then feedback gate y else -trit y) x) high

set_option maxHeartbeats 2000000 in
theorem essential : ∀ (p h : Bool) (k : Tap), ∃ v : Tap → Bool,
    rule p true h (Function.update v k (!v k)) ≠ rule p true h v := by
  decide

def coord (m : ℕ) : Fin m × Bool ≃ Fin (2*m) :=
  (prodComm _ _).trans ((prodCongr finTwoEquiv.symm (Equiv.refl _)).trans finProdFinEquiv)

def encode (m : ℕ) : State (2*m) ≃ Word m :=
  ((arrowCongr (coord m).symm (Equiv.refl Bool)).trans (Equiv.curry _ _ _)).trans
    (piCongrRight fun _ => code)

theorem decode {m : ℕ} (x : State (2*m)) (i : Fin m) (h : Bool) :
    x (coord m (i,h)) = code.symm (encode m x i) h :=
  congrFun (code.symm_apply_apply (fun k => x (coord m (i,k)))).symm h

def taps {m : ℕ} (i j : Fin m) (t : Tap) := coord m ((if t.1 then j else i), t.2)

theorem taps_inj {m : ℕ} {i j : Fin m} (h : i ≠ j) : Function.Injective (taps i j) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ he
  cases a <;> cases c <;> simp_all [taps, h.symm]


def LocalRows {n : ℕ} (F : Bool → Perm (State n)) : Prop :=
  ∀ i, ∃ (t : Tap → Fin n) (p h : Bool), Function.Injective t ∧
    ∀ b x, F b x i = rule p b h (x ∘ t)

theorem family (m : ℕ) (hm : 2 ≤ m) :
    ∃ F : Bool → Perm (State (2*m)), LocalRows F ∧
      ∀ b, sign (F b) = if b then -1 else 1 := by
  cases m with
  | zero => omega
  | succ m =>
    choose P hs hi hl using fun b => ringExists m b 0
    let F := fun b => transport (encode (m+1)) (P b)
    have get (b x i h) : F b x (coord (m+1) (i,h)) =
        code.symm (P b (encode (m+1) x) i) h := by
      rw [decode (F b x) i h, show encode (m+1) (F b x) = _ from transport_apply _ _ _]
    refine ⟨F, ?_, fun b => (sign_transport _ _).trans (hs b)⟩
    intro r
    obtain ⟨⟨i,h⟩, rfl⟩ := (coord (m+1)).surjective r
    cases i using Fin.lastCases with
    | last =>
      refine ⟨taps (Fin.last m) 0, true, h, taps_inj (by intro he; simp at he; omega), ?_⟩
      intro b x
      rw [get, hl, zero_add]
      rfl
    | cast i =>
      refine ⟨taps i.castSucc i.succ, false, h, taps_inj (by
        intro he; have := congrArg Fin.val he; simp at this), ?_⟩
      intro b x
      rw [get, hi]
      rfl

variable {n : ℕ}

theorem exact_degree {F : Bool → Perm (State n)} (hf : LocalRows F) (i : Fin n) :
    inDeg (F true) i = 4 := by
  obtain ⟨t,p,h,ht,he⟩ := hf i
  have eq : inputs (F true) i = univ.image t := by
    ext j
    rw [mem_inputs, mem_image]
    constructor
    · rintro ⟨x,hx⟩
      by_contra! hn
      apply hx
      rw [he, he]
      congr 1
      funext k
      simp [hn k (mem_univ k)]
    · rintro ⟨k,_,rfl⟩
      obtain ⟨v,hv⟩ := essential p h k
      obtain ⟨x,hx⟩ := ht.surjective_comp_right (γ := Bool) v
      change x ∘ t = v at hx
      subst v
      refine ⟨x, ?_⟩
      rw [he, he]
      have hu : (Function.update x (t k) (!x (t k))) ∘ t =
          Function.update (x ∘ t) k (!(x ∘ t) k) := by
        funext l
        by_cases e : l = k
        · simp [e]
        simp [e, show t l ≠ t k from ht.ne e]
      rwa [hu]
  change (inputs (F true) i).card = 4
  rw [eq, card_image_of_injective _ ht, card_univ]
  simp [Tap]

def control (n : ℕ) : State (n+1) ≃ Bool × State n :=
  (Fin.snocEquiv (fun _ : Fin (n+1) => Bool)).symm

theorem gated_degree {F : Bool → Perm (State n)} (hf : LocalRows F)
    (i : Fin (n+1)) : inDeg (transport (control n) (prodCongrRight F)) i ≤ 5 := by
  let G := transport (control n) (prodCongrRight F)
  have he (x : State (n+1)) : control n (G x) =
      (x (Fin.last n), F (x (Fin.last n)) (fun k => x k.castSucc)) :=
    transport_apply _ _ _
  cases i using Fin.lastCases with
  | last =>
    have hf' (x) : G x (Fin.last n) = x (Fin.last n) := congrArg Prod.fst (he x)
    have sub : inputs G (Fin.last n) ⊆ {Fin.last n} := by
      intro j hj
      obtain ⟨x,hx⟩ := mem_inputs.mp hj
      by_contra hn
      simp only [mem_singleton] at hn
      exact hx (by simp [hf', Ne.symm hn])
    exact (card_le_card sub).trans (by simp)
  | cast i =>
    obtain ⟨t,p,h,_,hr⟩ := hf i
    let u := fun k => (t k).castSucc
    have hg (x) : G x i.castSucc = rule p (x (Fin.last n)) h (x ∘ u) :=
      (congrArg (fun z => z.2 i) (he x)).trans (hr _ _)
    have sub : inputs G i.castSucc ⊆ insert (Fin.last n) (univ.image u) := by
      intro j hj
      obtain ⟨x,hx⟩ := mem_inputs.mp hj
      by_contra hn
      simp only [mem_insert, mem_image, mem_univ, true_and, not_or, not_exists] at hn
      apply hx
      rw [hg, hg, Function.update_of_ne (Ne.symm hn.1)]
      congr 1
      funext k
      simp [hn.2 k]
    apply (card_le_card sub).trans
    apply (card_insert_le _ _).trans
    have := card_image_le (f := u) (s := univ)
    simp [Tap] at this
    omega

end Ring

theorem even_n_deg4_odd (m : ℕ) (hm : 2 ≤ m) :
    ∃ F : Perm (State (2*m)), (∀ i, inDeg F i = 4) ∧ sign F = -1 := by
  obtain ⟨F,hf,hs⟩ := Ring.family m hm
  exact ⟨F true, Ring.exact_degree hf, hs true⟩

theorem odd_n_deg5_odd (m : ℕ) (hm : 2 ≤ m) :
    ∃ F : Perm (State (2*m+1)), (∀ i, inDeg F i ≤ 5) ∧ sign F = -1 := by
  obtain ⟨F,hf,hs⟩ := Ring.family m hm
  refine ⟨_, Ring.gated_degree hf, ?_⟩
  rw [sign_transport, sign_prodCongrRight, Fintype.prod_bool, hs, hs]
  simp


end
end Formal.Proofs.OddBoundedAutomata
