module

public import TrueFourCycleNativeSideRowMass
@[expose] public section

/-! One common occurrence tape can carry all retained late paid rows.
After the later rows fork away from the retained gate paths, the exact
joint likelihood factors conditional on their own pinned clocks. This
does not condition on candidate acceptances along an unobserved path. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Eager
open JSP960.BookSingleSurvival.CompetitionCones JSP960.BookSingleSurvival.CompetitionConditioning
open JSP960.BookSingleSurvival.CandidateIntegral JSP960.BookSingleSurvival.PreparedCalibration
open JSP960.BookJointSurvival JSP960.BookJointSurvival.FirstRead JSP960.BookPrivateCavity
open Set MeasureTheory
open scoped List ENNReal BigOperators
noncomputable section

variable {R : Type*} {g : Graph} {os : List Offer} {B : ℕ}

theorem actual_retained_candidate_cones_disjoint
    {I J : Type*} (owner : I→J) (c : J→Call R g os B)
    (gate : Set (List (OfferType os))) (a : I→Address R g os B)
    (hCat : ∀ i,a i∈retainedSideCatalog gate (c (owner i)))
    (hInj : ∀ i j,owner i=owner j→a i=a j→i=j)
    (hCovers : ∀ j,∃ w∈gate,callStem (c j)<+:w)
    (hSame : ∀ i j,i≠j→callStem (c i)=callStem (c j)→
      Disjoint (trueSideChoices (retainedSideCatalog gate) (c i))
        (trueSideChoices (retainedSideCatalog gate) (c j))) :
    Pairwise (fun i j=>Disjoint (Cone (a i)) (Cone (a j))) := by
  have hCaller (i : I) : (a i).1=c (owner i) :=
    (catalog_mem.mp (retainedSideCatalog_subset gate _ (hCat i))).1
  have hSide (i : I) : (a i).2∈trueSideChoices (retainedSideCatalog gate) (c (owner i)) := by
    change (c (owner i),(a i).2)∈retainedSideCatalog gate (c (owner i))
    have ha : ((a i).1,(a i).2)∈retainedSideCatalog gate (c (owner i)) := by
      simpa only [Prod.eta] using hCat i
    simpa only [hCaller] using ha
  have hDis := side_word_cones_pairwise (callStem∘c)
    (trueSideChoices (retainedSideCatalog gate)∘c) hSame
    (fun i j _ x hx=>retainedSideCatalog_avoids_retained_stem (hCovers j) hx)
  intro i j hne
  by_cases h : owner i=owner j
  · have hh : (a i).2≠(a j).2 := by
      intro he
      exact hne (hInj i j h (Prod.ext ((hCaller i).trans ((congrArg c h).trans (hCaller j).symm)) he))
    apply two_competitors_disjoint (pre:=callStem (c (owner i))) (tail:=[]) (extra:=[])
      _ _ (a i).2 (a j).2
    · unfold word callStem; rw [hCaller]
    · unfold word callStem; rw [hCaller,←h]
    · exact hh
  · rw [Set.disjoint_left]
    intro q hi hj
    have hW (i : I) (ha : q∈Cone (a i)) :
        word q∈SideWordCone (callStem (c (owner i))) (trueSideChoices (retainedSideCatalog gate) (c (owner i))) := by
      refine ⟨(a i).2,hSide i,?_⟩
      simpa only [word,callStem,hCaller] using ha.2
    exact Set.disjoint_left.mp (hDis h) (hW i hi) (hW j hj)

theorem retained_pinned_gate_outside_candidate
    {gate : Set (List (OfferType os))} {c : Call R g os B}
    {a p : Address R g os B} (ha : a∈retainedSideCatalog gate c)
    (hp : addressGateWord p∈gate) : p∉Cone a := by
  intro h
  have hC : a.1=c := (catalog_mem.mp (retainedSideCatalog_subset gate _ ha)).1
  have hx : a.2∈trueSideChoices (retainedSideCatalog gate) c := by
    change (c,a.2)∈retainedSideCatalog gate c
    have hb : (a.1,a.2)∈retainedSideCatalog gate c := by simpa only [Prod.eta] using ha
    simpa only [hC] using hb
  exact (retainedSideCatalog_avoids_gate hx _ hp) (by
    simpa only [word,addressGateWord,callStem,hC] using h.2)

variable [Fintype R]
variable {I P : Type*} [Fintype I] [DecidableEq I] [Fintype P]

def PinnedGateClocks (pin : P↪Address R g os B) (get : Address R g os B→ℝ) : P→ℝ :=
  fun p=>get (pin p)

theorem fixed_retained_private_competitor_product_integral
    (a : I→Address R g os B)
    (hDis : Pairwise (fun i j=>Disjoint (Cone (a i)) (Cone (a j))))
    (fuel : I→ℕ) (hCap : ∀ i,(a i).1.history.back.length+fuel i≤B)
    (pin : P↪Address R g os B) (hPin : ∀ p i,pin p∉Cone (a i))
    (slot : I→P) (F : Set (P→ℝ)) (hF : MeasurableSet F) :
    (JSP960.PriorityClockLaw.clockMeasure clockMeasure)
      {get | PinnedGateClocks pin get∈F ∧
        ∀ i,get (a i)<get (pin (slot i)) → rawFailed (a i) (fuel i) get} =
    ∫⁻ t in F,∏ i,failMass (a i) (fuel i) (t (slot i))
       ∂(JSP960.PriorityClockLaw.clockMeasure clockMeasure) := by
  classical
  letI : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
  let key : P↪{q // assignCone a q=none} := ⟨fun p=>⟨pin p,assign_none_of_outside a _ (hPin p)⟩,
    fun _ _ h=>pin.injective (congrArg Subtype.val h)⟩
  let K : Other a→P→ℝ := fun x p=>x (key p)
  let cut : Other a→I→ℝ := fun x i=>K x (slot i)
  let G := K ⁻¹' F
  have hM (i : I) : Measurable (fun x=>cut x i) := measurable_pi_apply _
  have hKP : MeasurePreserving K (JSP960.PriorityClockLaw.clockMeasure clockMeasure)
      (JSP960.PriorityClockLaw.clockMeasure clockMeasure) := clock_marginal_embedding clockMeasure key
  have hG : MeasurableSet G := hF.preimage hKP.measurable
  have hE : {get | PinnedGateClocks pin get∈F ∧
      ∀ i,get (a i)<get (pin (slot i)) → rawFailed (a i) (fuel i) get} =
      {get | other a get∈G ∧∀ i,get (a i)<cut (other a get) i → rawFailed (a i) (fuel i) get} := rfl
  rw [hE,JSP960.PriorityClockLaw.clockMeasure,
    dynamic_cutoff_factorization clockMeasure a hDis fuel hCap cut hM G hG]
  have hEq (x : Other a) (i : I) :
    (Measure.pi (fun _ : {q // assignCone a q=some i}=>clockMeasure))
      (allowedCompetitor a i fuel (cut x))=failMass (a i) (fuel i) (cut x i) := by
    rw [local_failure_integral clockMeasure a hDis fuel hCap (cut x) i]
    exact (raw_failure_complement clockMeasure (a i) (fuel i) (hCap i) (cut x i)).symm
  simp only [hEq]
  have hMap : Measure.map K ((JSP960.PriorityClockLaw.clockMeasure clockMeasure).restrict G) =
      (JSP960.PriorityClockLaw.clockMeasure clockMeasure).restrict F := by
    rw [← Measure.restrict_map hKP.measurable hF,hKP.map_eq]
  rw [←hMap]
  -- The integrand depends on the pinned clocks alone.
  have hIntegrand : Measurable (fun t : P→ℝ=>∏ i,failMass (a i) (fuel i) (t (slot i))) := by
    apply Finset.measurable_prod
    intro i _
    have hAnti : Antitone (failMass (a i) (fuel i)) := by
      intro u v huv
      unfold failMass
      exact measure_mono (fun get hget hs=>hget (lt_of_lt_of_le hs huv))
    exact hAnti.measurable.comp (measurable_pi_apply _)
  rw [lintegral_map hIntegrand hKP.measurable]
  rfl

end
end JSP960.TrueFourCycle

