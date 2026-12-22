module

public import TrueFourCycleNativeRetainedRows
@[expose] public section

/-! The designated private rows need not all use the same X/Y/W
replica. One predictable selector stitches the incomparable
competitor cones and pinned gates into one tape; injection is by
the entire logical address, even if a physical type repeats. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Eager
open JSP960.BookSingleSurvival.CompetitionCones JSP960.BookSingleSurvival.CompetitionConditioning
open JSP960.BookSingleSurvival.PreparedCalibration
open JSP960.BookJointSurvival JSP960.BookJointSurvival.FirstRead JSP960.BookPrivateCavity
open Set MeasureTheory
open scoped ENNReal BigOperators
noncomputable section
variable {R : Type*} [Fintype R] {g : Graph} {os : List Offer} {B : ℕ}
variable {I P Rep : Type*} [Fintype I] [DecidableEq I] [Fintype P] [Fintype Rep]

set_option maxHeartbeats 2100000 in
theorem retained_private_competitor_product_with_replica_selectors
    (a : I→Address R g os B)
    (hDis : Pairwise (fun i j=>Disjoint (Cone (a i)) (Cone (a j))))
    (fuel : I→ℕ) (hCap : ∀ i,(a i).1.history.back.length+fuel i≤B)
    (pin : P↪Address R g os B) (hPin : ∀ p i,pin p∉Cone (a i))
    (default : Rep) (rPin : P→Rep) (rSide : I→Address R g os B→Rep)
    (slot : I→P) (F : Set (P→ℝ)) (hF : MeasurableSet F) :
    (JSP960.PriorityClockLaw.clockMeasure clockMeasure)
      {x : Address R g os B×Rep→ℝ |
        (fun p=>x (pin p,rPin p))∈F ∧
        ∀ i,x (a i,rSide i (a i))<x (pin (slot i),rPin (slot i)) →
          rawFailed (a i) (fuel i) (fun q=>x (q,rSide i q))} =
    ∫⁻ t in F,∏ i,failMass (a i) (fuel i) (t (slot i))
       ∂(JSP960.PriorityClockLaw.clockMeasure clockMeasure) := by
  classical
  let : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
  let rep (q : Address R g os B) : Rep :=
    if h : ∃ p,pin p=q then rPin (Classical.choose h)
    else match assignCone a q with | none=>default | some i=>rSide i q
  have hAtPin (p : P) : rep (pin p)=rPin p := by
    have h : ∃ z,pin z=pin p := ⟨p,rfl⟩
    have hh : pin (Classical.choose h)=pin p := Classical.choose_spec h
    simpa only [rep,dite_eq_left h] using congrArg rPin (pin.injective hh)
  have hAtSide (i : I) (q : Address R g os B) (hq : q∈Cone (a i)) : rep q=rSide i q := by
    unfold rep
    have hNo : ¬∃ p,pin p=q := by
      rintro ⟨p,rfl⟩
      exact hPin p i hq
    rw [dite_eq_right hNo,assignCone_of_mem a hDis i q hq]
  let key : Address R g os B↪(Address R g os B×Rep) := ⟨fun q=>(q,rep q),fun _ _ h=>congrArg Prod.fst h⟩
  let lift (x : Address R g os B×Rep→ℝ) : Address R g os B→ℝ := x∘key
  let S : Set (Address R g os B→ℝ) := {get | PinnedGateClocks pin get∈F ∧
        ∀ i,get (a i)<get (pin (slot i)) → rawFailed (a i) (fuel i) get}
  have hS : MeasurableSet S := by
    have hP : Measurable (PinnedGateClocks pin) :=
      Measurable.of_eval (fun _=>measurable_pi_apply _)
    have hE (i : I) : MeasurableSet {get : Address R g os B→ℝ |
        get (a i)<get (pin (slot i)) → rawFailed (a i) (fuel i) get} := by
      have hU : MeasurableSet {get : Address R g os B→ℝ | get (a i)<get (pin (slot i))} :=
        measurableSet_lt (measurable_pi_apply _) (measurable_pi_apply _)
      have hV := rawFailed_measurable (a i) (fuel i) (fun (x : Address R g os B→ℝ)=>x)
        measurable_pi_apply
      convert hU.compl.union hV using 1
      ext get
      simp only [mem_ofPred_eq,mem_union,mem_compl_iff]
      tauto
    have he : S=(PinnedGateClocks pin ⁻¹' F) ∩
        (⋂ i, {get : Address R g os B→ℝ |
          get (a i)<get (pin (slot i)) → rawFailed (a i) (fuel i) get}) := by
      ext get
      simp [S]
    rw [he]
    exact (hF.preimage hP).inter (MeasurableSet.iInter hE)
  have hPre : lift ⁻¹' S ={x : Address R g os B×Rep→ℝ |
        (fun p=>x (pin p,rPin p))∈F ∧
        ∀ i,x (a i,rSide i (a i))<x (pin (slot i),rPin (slot i)) →
          rawFailed (a i) (fuel i) (fun q=>x (q,rSide i q))} := by
    ext x
    have hP : PinnedGateClocks pin (lift x)=(fun p=>x (pin p,rPin p)) := by
      funext p
      change x (pin p,rep (pin p))=_
      rw [hAtPin]
    have hC (i : I) : lift x (a i)=x (a i,rSide i (a i)) := by
      change x (a i,rep (a i))=_
      rw [hAtSide i _ (self_cone _)]
    have hK (i : I) : lift x (pin (slot i))=x (pin (slot i),rPin (slot i)) := congrFun hP _
    have hBr (i : I) :
        rawFailed (a i) (fuel i) (lift x)↔rawFailed (a i) (fuel i) (fun q=>x (q,rSide i q)) := by
      unfold rawFailed
      rw [branch_congr (a i) (fuel i) (hCap i) _ _ (by
        intro q hq
        change x (q,rep q)=_
        rw [hAtSide i q hq])]
    simp only [mem_preimage,S,mem_ofPred_eq,hP,hC,hK,hBr]
  rw [←hPre]
  have hProjection := (clock_marginal_embedding clockMeasure key).measure_preimage hS.nullMeasurableSet
  calc
    _ = (JSP960.PriorityClockLaw.clockMeasure clockMeasure) S := hProjection
    _ = _ := fixed_retained_private_competitor_product_integral a hDis fuel hCap pin hPin slot F hF

end
end JSP960.TrueFourCycle

