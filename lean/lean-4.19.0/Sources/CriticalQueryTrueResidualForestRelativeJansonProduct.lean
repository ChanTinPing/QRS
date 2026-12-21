module

public import CriticalQueryTrueResidualForestRelativeJansonStep
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset Reference
open scoped Classical
noncomputable section
variable {Ω I : Type*} [Fintype Ω] [DecidableEq I]

theorem forest_janson_relative_product (P : FiniteLaw Ω) (A : I→Ω→Prop)
    (S : Finset I) (D : I→Finset I)
    (hP : ∀ i∈S,eventProb P (A i)<1)
    (hInd : ∀ i∈S,∀ T⊆S.erase i,eventProb P (fun x=>A i x∧avoids A (T\D i) x)=
      eventProb P (A i)*eventProb P (avoids A (T\D i)))
    (hAnti : ∀ i∈S,∀ T⊆S.erase i,∀ j∈D i,
      eventProb P (fun x=>(A i x∧A j x)∧avoids A (T\D i) x) ≤
      eventProb P (fun x=>A i x∧A j x)*eventProb P (avoids A (T\D i)))
    (hDown : ∀ i∈S,∀ T⊆S.erase i,
      eventProb P (fun x=>A i x∧avoids A T x)≤eventProb P (A i)*eventProb P (avoids A T)) :
    let M := ∏ i∈S,(1-eventProb P (A i))
    let J := ∑ i∈S,(∑ j∈D i,eventProb P (fun x=>A i x∧A j x))/(1-eventProb P (A i))
    M≤eventProb P (avoids A S) ∧ eventProb P (avoids A S)≤M*Real.exp J := by
  classical
  let p := fun i=>1-eventProb P (A i)
  let w := fun i=>∑ j∈D i,eventProb P (fun x=>A i x∧A j x)
  change (∏ i∈S,p i)≤eventProb P (avoids A S) ∧
    eventProb P (avoids A S)≤(∏ i∈S,p i)*Real.exp (∑ i∈S,w i/p i)
  induction S using Finset.induction_on with
  | empty =>
    have h : eventProb P (avoids A ∅)=1 := by unfold eventProb; simp [avoids,P.total]
    rw [h]
    simp
  | insert i S hi ih =>
    have hs : S⊆insert i S := fun _=>mem_insert_of_mem
    have ha : i∈insert i S := mem_insert_self _ _
    have hk : (insert i S).erase i=S := erase_insert hi
    have hSmall (j : I) (hj : j∈S) : S.erase j⊆(insert i S).erase j :=
      erase_subset_erase _ hs
    have H := ih (fun j hj=>hP j (hs hj))
      (fun j hj T hT=>hInd j (hs hj) T (hT.trans (hSmall j hj)))
      (fun j hj T hT k hk=>hAnti j (hs hj) T (hT.trans (hSmall j hj)) k hk)
      (fun j hj T hT=>hDown j (hs hj) T (hT.trans (hSmall j hj)))
    have hPart : S⊆(insert i S).erase i := by rw [hk]
    have hp : 0<p i := sub_pos.mpr (hP i ha)
    have hw : 0≤w i := sum_nonneg (fun _ _=>eventProb_nonneg _ _)
    have hUpper := forest_janson_relative_insert P A S (D i) i (hInd i ha S hPart) (hAnti i ha S hPart)
    change eventProb P (avoids A (insert i S))≤(p i+w i)*eventProb P (avoids A S) at hUpper
    have hL : p i*eventProb P (avoids A S)≤eventProb P (avoids A (insert i S)) := by
      have h := hDown i ha S hPart
      rw [eventProb_avoids_insert]
      unfold p
      nlinarith only [h]
    have hExp : p i+w i≤p i*Real.exp (w i/p i) := by
      have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (w i/p i)) hp.le
      rw [mul_add,mul_one,mul_div_cancel₀ _ hp.ne',add_comm] at h
      exact h
    rw [prod_insert hi,sum_insert hi,Real.exp_add]
    constructor
    · exact (mul_le_mul_of_nonneg_left H.1 hp.le).trans hL
    · refine hUpper.trans ?_
      refine (mul_le_mul_of_nonneg_right hExp (eventProb_nonneg P _)).trans ?_
      refine (mul_le_mul_of_nonneg_left H.2 (mul_nonneg hp.le (Real.exp_nonneg _))).trans_eq ?_
      ring

#print axioms forest_janson_relative_product
end
end JSP960.CriticalQuery.FixedSample
