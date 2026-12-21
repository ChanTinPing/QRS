module

public import CriticalQueryTrueResidualForestRelativeJanson
@[expose] public section

/-! Relative avoidance by adding only the constraints that can couple
visible and hidden coordinates, retaining exact base avoidance mass. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Reference
noncomputable section
variable {Ω I : Type*} [Fintype Ω] [DecidableEq I]

set_option maxHeartbeats 2600000 in
theorem native_relative_veto_over_base (P : FiniteLaw Ω) (A : I→Ω→Prop)
    (F B S : Finset I) (D : I→Finset I) (hB : B⊆F) (hS : S⊆F) (hBS : Disjoint B S)
    (hP : ∀ i∈F,eventProb P (A i)<1)
    (hInd : ∀ i∈F,∀ T⊆F.erase i,eventProb P (fun x=>A i x∧avoids A (T\D i) x)=
      eventProb P (A i)*eventProb P (avoids A (T\D i)))
    (hAnti : ∀ i∈F,∀ T⊆F.erase i,∀ j∈D i,
      eventProb P (fun x=>(A i x∧A j x)∧avoids A (T\D i) x)≤
      eventProb P (fun x=>A i x∧A j x)*eventProb P (avoids A (T\D i)))
    (hDown : ∀ i∈F,∀ T⊆F.erase i,
      eventProb P (fun x=>A i x∧avoids A T x)≤eventProb P (A i)*eventProb P (avoids A T)) :
    let M := ∏ i∈S,(1-eventProb P (A i))
    let J := ∑ i∈S,(∑ j∈D i,eventProb P (fun x=>A i x∧A j x))/(1-eventProb P (A i))
    M*eventProb P (avoids A B)≤eventProb P (avoids A (B∪S)) ∧
      eventProb P (avoids A (B∪S))≤M*eventProb P (avoids A B)*Real.exp J := by
  classical
  let p := fun i=>1-eventProb P (A i)
  let w := fun i=>∑ j∈D i,eventProb P (fun x=>A i x∧A j x)
  change (∏ i∈S,p i)*eventProb P (avoids A B)≤eventProb P (avoids A (B∪S)) ∧
    eventProb P (avoids A (B∪S))≤(∏ i∈S,p i)*eventProb P (avoids A B)*Real.exp (∑ i∈S,w i/p i)
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    have hiF : i∈F := hS (mem_insert_self _ _)
    have hiB : i∉B := fun h=>disjoint_left.mp hBS h (mem_insert_self _ _)
    have hS₀ : S⊆F := (subset_insert _ _).trans hS
    have hBS₀ : Disjoint B S := hBS.mono_right (subset_insert _ _)
    have hPart : B∪S⊆F.erase i := by
      intro j hj
      rcases mem_union.mp hj with hj|hj
      · exact mem_erase.mpr ⟨fun h=>hiB (h ▸ hj),hB hj⟩
      · exact mem_erase.mpr ⟨fun h=>hi (h ▸ hj),hS₀ hj⟩
    have H := ih hS₀ hBS₀
    have hp : 0<p i := sub_pos.mpr (hP i hiF)
    have hw : 0≤w i := sum_nonneg (fun _ _=>eventProb_nonneg _ _)
    have hUpper := forest_janson_relative_insert P A (B∪S) (D i) i (hInd i hiF _ hPart) (hAnti i hiF _ hPart)
    change eventProb P (avoids A (insert i (B∪S)))≤(p i+w i)*eventProb P (avoids A (B∪S)) at hUpper
    have hL : p i*eventProb P (avoids A (B∪S))≤eventProb P (avoids A (insert i (B∪S))) := by
      have h := hDown i hiF _ hPart
      rw [eventProb_avoids_insert]
      unfold p
      nlinarith only [h]
    have hExp : p i+w i≤p i*Real.exp (w i/p i) := by
      have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (w i/p i)) hp.le
      rw [mul_add,mul_one,mul_div_cancel₀ _ hp.ne',add_comm] at h
      exact h
    rw [union_insert,prod_insert hi,sum_insert hi,Real.exp_add]
    constructor
    · have hMul : (p i*(∏ j∈S,p j))*eventProb P (avoids A B)≤
          p i*eventProb P (avoids A (B∪S)) := by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left H.1 hp.le
      exact hMul.trans hL
    · refine hUpper.trans ?_
      refine (mul_le_mul_of_nonneg_right hExp (eventProb_nonneg P _)).trans ?_
      refine (mul_le_mul_of_nonneg_left H.2 (mul_nonneg hp.le (Real.exp_nonneg _))).trans_eq ?_
      ring

variable {X : Type*} [Fintype X] [DecidableEq X]

theorem native_bitfield_relative_veto_over_base (F B S : Finset I) (M : I→Finset X)
    (q : ℝ) (hq : 0≤q) (h1 : q<1) (hB : B⊆F) (hS : S⊆F) (hBS : Disjoint B S)
    (hF : ∀ i∈F,0<(M i).card) :
    let P := bitField q hq h1.le
    let A := fun i=>allPresent (M i)
    let W := ∏ i∈S,(1-q^(M i).card)
    let J := ∑ i∈S,∑ j∈(F.erase i).filter (fun j=>¬Disjoint (M i) (M j)),q^(M i∪M j).card/(1-q^(M i).card)
    W*eventProb P (avoids A B)≤eventProb P (avoids A (B∪S)) ∧
      eventProb P (avoids A (B∪S))≤W*eventProb P (avoids A B)*Real.exp J := by
  classical
  dsimp only
  let P : FiniteLaw (X→Bool) := bitField q hq h1.le
  let A := fun i=>allPresent (M i)
  let D := fun i=>(F.erase i).filter (fun j=>¬Disjoint (M i) (M j))
  have hA (i : I) : ∀ x y,forestBoolOrder x y→A i x→A i y :=
    fun x y h hx t ht=>h t (hx t ht)
  have hBA (T : Finset I) : ∀ x y,forestBoolOrder x y→avoids A T y→avoids A T x :=
    fun x y h hy i hi hx=>hy i hi (hA i x y h hx)
  have hStrict (i : I) (hi : i∈F) : eventProb P (A i)<1 := by
    unfold P A; rw [eventProb_all_present]
    exact pow_lt_one₀ hq h1 (hF i hi).ne'
  have hI (i : I) (_hi : i∈F) (T : Finset I) (hT : T⊆F.erase i) :
      eventProb P (fun x=>A i x∧avoids A (T\D i) x)=eventProb P (A i)*eventProb P (avoids A (T\D i)) := by
    apply eventProb_disjoint_edge_families M i (T\D i) q hq h1.le
    intro j hj
    by_contra hn
    exact (mem_sdiff.mp hj).2 (mem_filter.mpr ⟨hT (mem_sdiff.mp hj).1,hn⟩)
  have hJ (i : I) (_hi : i∈F) (T : Finset I) (_hT : T⊆F.erase i) (j : I) (_hj : j∈D i) :
      eventProb P (fun x=>(A i x∧A j x)∧avoids A (T\D i) x)≤
      eventProb P (fun x=>A i x∧A j x)*eventProb P (avoids A (T\D i)) :=
    forest_bitfield_event_negative_assoc q hq h1.le _ _
      (fun x y h hx=>⟨hA i x y h hx.1,hA j x y h hx.2⟩) (hBA _)
  have hDown (i : I) (_hi : i∈F) (T : Finset I) (_hT : T⊆F.erase i) :
      eventProb P (fun x=>A i x∧avoids A T x)≤eventProb P (A i)*eventProb P (avoids A T) :=
    forest_bitfield_event_negative_assoc q hq h1.le _ _ (hA i) (hBA _)
  have h := native_relative_veto_over_base P A F B S D hB hS hBS hStrict hI hJ hDown
  dsimp only [P,A,D] at h
  simp only [allPresent_and,eventProb_all_present,Finset.sum_div] at h
  exact h

#print axioms native_bitfield_relative_veto_over_base
end
end JSP960.CriticalQuery.FixedSample
