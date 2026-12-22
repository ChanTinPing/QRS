module

public import BookPrivateCavitySameMStaticTrueDegreeGateActualTapeMeasure
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset MeasureTheory JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical ENNReal
noncomputable section

def degreeGateActualClockExtend (u v : ℕ) (s0 : Offer) (T : Finset Offer) (d : ℕ) :
    let c := degreeGateLayers T (degreeGateCoverStart u v s0) d
    ({t // t∈c.roster}→ℝ)→DegreeGateWordOffer→ℝ := by
  intro c C q
  exact if h : q∈degreeGateDirectRoster T d (canonicalEdge u v) none then
    C ((degreeGateNativeAtlas u v s0 T d).symm ⟨q,h⟩) else 0

theorem degree_gate_extend_actual (u v : ℕ) (s0 : Offer) (T : Finset Offer) (d : ℕ) :
    let c := degreeGateLayers T (degreeGateCoverStart u v s0) d
    let hc := degree_gate_tree_layers T _ (degree_gate_tree_start u v s0) d
    ∀ (C : {t // t∈c.roster}→ℝ) (t : {t // t∈c.roster}),
      degreeGateActualClockExtend u v s0 T d C (degreeGateCandidateCode c hc t.1)=C t := by
  intro c hc C t
  let φ := degreeGateNativeAtlas u v s0 T d
  have hT : degreeGateCandidateCode c hc t.1∈degreeGateDirectRoster T d (canonicalEdge u v) none := (φ t).2
  unfold degreeGateActualClockExtend
  rw [dite_eq_left hT]
  change C (φ.symm (φ t))=C t
  rw [Equiv.symm_apply_apply]

theorem degree_gate_extend_tape (u v : ℕ) (s0 : Offer) (T : Finset Offer) (d : ℕ) :
    let K := degreeGateEdgeCatalog T
    let e := canonicalEdge u v
    ∀ (x : K.PrivateTape d e none) (i : K.GatedTapeIndex d e none),
      degreeGateActualClockExtend u v s0 T d
        (fun j=>K.flattenGatedTape d e none x ((degreeGateNativeTapeIndex u v s0 T d).symm j))
        (degreeGateCatalogAddress T d e none i) = K.flattenGatedTape d e none x i := by
  intro K e x i
  let ψ := degreeGateCatalogRosterEquiv T d e none
  let φ := degreeGateNativeAtlas u v s0 T d
  let g := degreeGateNativeTapeIndex u v s0 T d
  have hi : degreeGateCatalogAddress T d e none i∈degreeGateDirectRoster T d e none := (ψ i).2
  unfold degreeGateActualClockExtend
  rw [dite_eq_left hi]
  change K.flattenGatedTape d e none x (g.symm (φ.symm (ψ i)))=_
  change K.flattenGatedTape d e none x (g.symm (g i))=_
  rw [Equiv.symm_apply_apply]

local instance degreeGateOfferCountable : Countable Offer := by
  refine Function.Injective.countable (f := fun t : Offer=>(t.a,t.b,t.c)) ?_
  rintro ⟨a,b,c,ha,hb⟩ ⟨u,v,w,hu,hv⟩ h
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl,rfl,rfl⟩ := h
  rfl

theorem degree_gate_measurable_direct_survives (T : Finset Offer) (d : ℕ) :
    ∀ (e : Edge) (p : Option Offer) {X : Type*} [MeasurableSpace X]
      (C : X→DegreeGateWordOffer→ℝ) (s : X→ℝ), Measurable s →
      (∀ q,Measurable (fun x=>C x q)) →
      MeasurableSet {x | degreeGateDirectSurvives T d e p (C x) (s x)} := by
  induction d with
  | zero => intro e p X iX C s hs hC; simp [degreeGateDirectSurvives]
  | succ d ih =>
    intro e p X iX C s hs hC
    simp only [degreeGateDirectSurvives,Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro t
    apply MeasurableSet.iInter
    intro ht
    rw [← Set.compl_ofPred, Set.ofPred_or, Set.ofPred_and, Set.ofPred_and]
    apply MeasurableSet.compl
    apply (measurableSet_eq_fun (hC ([],t)) measurable_const).union
    refine (measurableSet_lt measurable_const (hC ([],t))).inter
      ((measurableSet_le (hC ([],t)) hs).inter ?_)
    simpa only [←Set.ofPred_forall] using (MeasurableSet.iInter fun (r : Edge)=>MeasurableSet.iInter fun (_ : r∈degreeGateFirstChildren e t)=>
      ih r (some t) (fun x=>C x∘degreeGatePrependCandidate [(t,r)]) (fun x=>C x ([],t))
        (hC ([],t)) (fun q=>hC _))

def degreeGateActualClockSurvival (u v : ℕ) (s0 : Offer) (T : Finset Offer) (d : ℕ) :
    Set ({t // t∈(degreeGateLayers T (degreeGateCoverStart u v s0) d).roster}→ℝ) :=
  {x | degreeGateDirectSurvives T d (canonicalEdge u v) none (degreeGateActualClockExtend u v s0 T d x) 1}

theorem degree_gate_actual_clock_event_measurable (u v : ℕ) (s0 : Offer) (T : Finset Offer) (d : ℕ) :
    MeasurableSet (degreeGateActualClockSurvival u v s0 T d) := by
  apply degree_gate_measurable_direct_survives T d _ _ _ _ measurable_const
  intro q
  unfold degreeGateActualClockExtend
  split
  · apply measurable_pi_apply
  · exact measurable_const

theorem degree_gate_actual_clock_survival_mass (u v : ℕ) (s0 : Offer) (T : Finset Offer) (d : ℕ)
    (μ : Offer→Measure ℝ) [∀ q,IsProbabilityMeasure (μ q)] :
    let c := degreeGateLayers T (degreeGateCoverStart u v s0) d
    let K := degreeGateEdgeCatalog T
    let e := canonicalEdge u v
    (Measure.pi fun j : {t // t∈c.roster}=>μ (c.physical j.1)) (degreeGateActualClockSurvival u v s0 T d) =
      (K.gatedTapeLaw μ d e none) {x | K.gatedSurvives d e none 1 x} := by
  intro c K e
  let f (x : K.PrivateTape d e none) (j : {t // t∈c.roster}) :=
    K.flattenGatedTape d e none x ((degreeGateNativeTapeIndex u v s0 T d).symm j)
  have hf : MeasurePreserving f (K.gatedTapeLaw μ d e none) (Measure.pi fun j=>μ (c.physical j.1)) :=
    degree_gate_native_tape_measure u v s0 T d μ
  rw [←hf.measure_preimage (degree_gate_actual_clock_event_measurable u v s0 T d).nullMeasurableSet]
  congr 1
  ext x
  exact degree_gate_direct_private_tape_eq T d e none _ 1 x (degree_gate_extend_tape u v s0 T d x)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
