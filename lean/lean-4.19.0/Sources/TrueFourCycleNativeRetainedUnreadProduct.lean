module

public import TrueFourCycleNativeRetainedReplica
public import TrueFourCycleNativeScopedConeFresh
@[expose] public section

/-! Pull the fixed-code late likelihood through a stopped history's
unread coordinates. Only the pinned gate clocks and *the complete
competitor cones* have to avoid the old history. The host attachment
may itself have been explored along other branches. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.CompetitionCones JSP960.BookSingleSurvival.CompetitionConditioning
open JSP960.BookSingleSurvival.PreparedCalibration
open JSP960.BookJointSurvival JSP960.BookJointSurvival.FirstRead JSP960.BookPrivateCavity
open Set MeasureTheory
open scoped ENNReal BigOperators
noncomputable section
variable {R : Type*} [Fintype R] {g : Graph} {os : List Offer} {B : ℕ}
variable {I P Rep Q : Type*}
variable [Fintype I] [DecidableEq I] [Fintype P] [Fintype Rep] [Fintype Q]

def retainedGateEvent
    (a : I→Address R g os B) (fuel : I→ℕ)
    (pin : P↪Address R g os B) (rPin : P→Rep) (rSide : I→Address R g os B→Rep)
    (slot : I→P) (F : Set (P→ℝ)) : Set (Address R g os B×Rep→ℝ) :=
  {x | (fun p=>x (pin p,rPin p))∈F ∧ ∀ i,x (a i,rSide i (a i))<x (pin (slot i),rPin (slot i)) →
    rawFailed (a i) (fuel i) (fun q=>x (q,rSide i q))}

omit [DecidableEq I] [Fintype P] [Fintype Rep] in
theorem measurable_retainedGateEvent
    (a : I→Address R g os B) (fuel : I→ℕ)
    (pin : P↪Address R g os B) (rPin : P→Rep) (rSide : I→Address R g os B→Rep)
    (slot : I→P) (F : Set (P→ℝ)) (hF : MeasurableSet F) :
    MeasurableSet (retainedGateEvent a fuel pin rPin rSide slot F) := by
  let map (x : Address R g os B×Rep→ℝ) (p : P) := x (pin p,rPin p)
  have hm : Measurable map := Measurable.of_eval (fun _=>measurable_pi_apply _)
  have hE (i : I) : MeasurableSet {x : Address R g os B×Rep→ℝ |
      x (a i,rSide i (a i))<x (pin (slot i),rPin (slot i)) →
        rawFailed (a i) (fuel i) (fun q=>x (q,rSide i q))} := by
    have hU : MeasurableSet {x : Address R g os B×Rep→ℝ |
      x (a i,rSide i (a i))<x (pin (slot i),rPin (slot i))} :=
      measurableSet_lt (measurable_pi_apply _) (measurable_pi_apply _)
    have hV := rawFailed_measurable (a i) (fuel i) (fun (x : Address R g os B×Rep→ℝ) q=>x (q,rSide i q))
      (fun _=>measurable_pi_apply _)
    convert hU.compl.union hV using 1
    ext x
    simp only [mem_ofPred_eq,mem_union,mem_compl_iff]
    tauto
  have hEq : retainedGateEvent a fuel pin rPin rSide slot F=(map⁻¹'F)∩
      (⋂ i,{x : Address R g os B×Rep→ℝ |
        x (a i,rSide i (a i))<x (pin (slot i),rPin (slot i)) →
          rawFailed (a i) (fuel i) (fun q=>x (q,rSide i q))}) := by
    ext x
    simp [retainedGateEvent,map]
  rw [hEq]
  exact (hF.preimage hm).inter (MeasurableSet.iInter hE)

set_option maxHeartbeats 2200000 in
theorem retained_private_gate_product_on_unread_coordinates
    (a : I→Address R g os B)
    (hDis : Pairwise (fun i j=>Disjoint (Cone (a i)) (Cone (a j))))
    (fuel : I→ℕ) (hCap : ∀ i,(a i).1.history.back.length+fuel i≤B)
    (pin : P↪Address R g os B) (hPin : ∀ p i,pin p∉Cone (a i))
    (default : Rep) (rPin : P→Rep) (rSide : I→Address R g os B→Rep)
    (slot : I→P) (F : Set (P→ℝ)) (hF : MeasurableSet F)
    (key : (Address R g os B×Rep)↪Q) (free : Q→Prop) [DecidablePred free]
    (hFreePin : ∀ p,free (key (pin p,rPin p)))
    (hFreeSide : ∀ i q,q∈Cone (a i)→free (key (q,rSide i q))) :
    (JSP960.PriorityClockLaw.clockMeasure clockMeasure)
      ((fun y : {q // free q}→ℝ => fun p=>fillUnread free y (key p))⁻¹'
        retainedGateEvent a fuel pin rPin rSide slot F) =
    ∫⁻ t in F,∏ i,failMass (a i) (fuel i) (t (slot i))
      ∂(JSP960.PriorityClockLaw.clockMeasure clockMeasure) := by
  classical
  let : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
  let S := retainedGateEvent a fuel pin rPin rSide slot F
  have hS : MeasurableSet S := measurable_retainedGateEvent a fuel pin rPin rSide slot F hF
  let embedding : {q // free q}↪Q := ⟨Subtype.val,Subtype.val_injective⟩
  let proj (x : Q→ℝ) : {q // free q}→ℝ := fun q=>x (embedding q)
  let K (y : {q // free q}→ℝ) (p : Address R g os B×Rep) := fillUnread free y (key p)
  have hK (p : Address R g os B×Rep) : Measurable (fun y=>K y p) := by
    by_cases h : free (key p)
    · simpa only [K,fillUnread,dite_eq_left h] using measurable_pi_apply (⟨key p,h⟩ : {q // free q})
    · simpa only [K,fillUnread,dite_eq_right h] using
        (measurable_const : Measurable (fun _ : ({q // free q}→ℝ)=>(0:ℝ)))
  have hSet : MeasurableSet (K⁻¹'S) := hS.preimage (Measurable.of_eval hK)
  have hEq : proj⁻¹'(K⁻¹'S)=(fun x : Q→ℝ=>fun p=>x (key p))⁻¹'S := by
    ext x
    have hW (p : Address R g os B×Rep) (hp : free (key p)) :
        K (proj x) p=x (key p) := by simp [K,proj,embedding,fillUnread,hp]
    have hTime (p : P) : K (proj x) (pin p,rPin p)=x (key (pin p,rPin p)) := hW _ (hFreePin p)
    have hA (i : I) : K (proj x) (a i,rSide i (a i))=x (key (a i,rSide i (a i))) :=
      hW _ (hFreeSide i _ (self_cone _))
    have hBr (i : I) :
        rawFailed (a i) (fuel i) (fun q=>K (proj x) (q,rSide i q)) ↔
        rawFailed (a i) (fuel i) (fun q=>x (key (q,rSide i q))) := by
      unfold rawFailed
      rw [branch_congr (a i) (fuel i) (hCap i) _ _ (fun q hq=>hW _ (hFreeSide i q hq))]
    simp only [mem_preimage,S,retainedGateEvent,mem_ofPred_eq,hTime,hA,hBr]
  have hL := (clock_marginal_embedding clockMeasure embedding).measure_preimage hSet.nullMeasurableSet
  have hR := (clock_marginal_embedding clockMeasure key).measure_preimage hS.nullMeasurableSet
  calc
    _ = (JSP960.PriorityClockLaw.clockMeasure clockMeasure) (proj⁻¹'(K⁻¹'S)) := hL.symm
    _ = (JSP960.PriorityClockLaw.clockMeasure clockMeasure) S := by rw [hEq]; exact hR
    _ = _ := retained_private_competitor_product_with_replica_selectors a hDis fuel hCap pin hPin
      default rPin rSide slot F hF

end
end JSP960.TrueFourCycle

