module

public import CriticalQuerySupercriticalIndependentMasks
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Reference
open scoped Classical
noncomputable section

def nativeMaskedBitCount {X : Type*} (S : Finset X) (w : X→Bool) : ℕ :=
  (S.filter (fun e=>w e=true)).card

def nativeBinomialTail (m d : ℕ) (q : ℝ) : ℝ :=
  ∑ j∈(range (m+1)).filter (fun j=>d≤j),forestBinomialMass m q j

theorem native_mask_count_eq_subtype {X : Type*} [DecidableEq X] (S : Finset X) (w : X→Bool) :
    (forestPositiveSites (fun e : ↥S=>w e.val)).card=nativeMaskedBitCount S w := by
  unfold forestPositiveSites nativeMaskedBitCount
  rw [←card_map (f:=Function.Embedding.subtype (fun e=>e∈S))]
  congr 1
  ext e
  simp [and_comm]

theorem native_bitfield_mask_count_exact
    {X : Type*} [Fintype X] [DecidableEq X] (S : Finset X) (d : ℕ) (q : ℝ) (hq : 0≤q) (h1 : q≤1) :
    eventProb (bitField (E:=X) q hq h1) (fun w=>d≤nativeMaskedBitCount S w)=
      nativeBinomialTail S.card d q := by
  have h := eventProb_bit_restrict S q hq h1 (fun w=>d≤(forestPositiveSites w).card)
  simp_rw [native_mask_count_eq_subtype] at h
  rw [h,native_bitfield_count_binomial_tail,Fintype.card_coe]
  rfl

theorem native_bitfield_two_remaining_stars
    {X : Type*} [Fintype X] [DecidableEq X] (S T : Finset X) (e : X)
    (hST : Disjoint S T) (heS : e∉S) (heT : e∉T)
    (d : ℕ) (q : ℝ) (hq : 0≤q) (h1 : q≤1) :
    eventProb (bitField (E:=X) q hq h1)
      (fun w=>w e=true ∧ d≤nativeMaskedBitCount S w ∧ d≤nativeMaskedBitCount T w)=
      q*nativeBinomialTail S.card d q*nativeBinomialTail T.card d q := by
  let P := bitField (E:=X) q hq h1
  let R := S∪T
  let A : (↥({e} : Finset X)→Bool)→Prop := fun z=>z ⟨e,mem_singleton_self _⟩=true
  let B : (↥R→Bool)→Prop := fun z=>
    d≤(forestPositiveSites (fun s : ↥S=>z ⟨s.val,mem_union_left _ s.property⟩)).card ∧
    d≤(forestPositiveSites (fun t : ↥T=>z ⟨t.val,mem_union_right _ t.property⟩)).card
  have hD : Disjoint ({e}:Finset X) R := by simp [R,heS,heT]
  have h := native_bitfield_disjoint_masks_independent ({e}:Finset X) R hD q hq h1 A B
  have hA := (eventProb_bit_restrict ({e}:Finset X) q hq h1 A).symm
  have hPin : (fun w : X→Bool=> A (fun s=>w s.val))=allPresent ({e}:Finset X) := by
    funext w
    apply propext
    simp [A,allPresent]
  rw [hPin,eventProb_all_present,card_singleton,pow_one] at hA
  have hB := (eventProb_bit_restrict R q hq h1 B).symm
  have hCounts : (fun w : X→Bool=> B (fun s=>w s.val))=
      fun w=>d≤nativeMaskedBitCount S w ∧ d≤nativeMaskedBitCount T w := by
    funext w
    dsimp only [B]
    rw [native_mask_count_eq_subtype,native_mask_count_eq_subtype]
  rw [hCounts] at hB
  have hN := native_bitfield_disjoint_masks_independent S T hST q hq h1
    (fun w=>d≤(forestPositiveSites w).card) (fun w=>d≤(forestPositiveSites w).card)
  simp_rw [native_mask_count_eq_subtype] at hN
  rw [native_bitfield_count_binomial_tail,native_bitfield_count_binomial_tail,Fintype.card_coe,Fintype.card_coe] at hN
  have hMain : (fun w : X→Bool => A (fun s=>w s.val) ∧ B (fun s=>w s.val))=
    (fun w=>w e=true ∧ d≤nativeMaskedBitCount S w ∧ d≤nativeMaskedBitCount T w) := by
    funext w
    change (w e=true ∧ B (fun s=>w s.val)) = _
    rw [show B (fun s=>w s.val)=(d≤nativeMaskedBitCount S w ∧ d≤nativeMaskedBitCount T w) from congrFun hCounts w]
  rw [hMain,hA,hB,hN] at h
  change _=q*(nativeBinomialTail S.card d q*nativeBinomialTail T.card d q) at h
  exact h.trans (by ring)

#print axioms native_bitfield_two_remaining_stars
end
end JSP960.CriticalQuery.FixedSample

