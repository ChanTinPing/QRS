module

public import SATReverseStarSupport
@[expose] public section

noncomputable section
open scoped Classical ENNReal Topology ProbabilityTheory
open MeasureTheory ProbabilityTheory InformationTheory Response.SATModel.EnergyBridge Response.SATModel.CensusReturn Filter Set
namespace Response.SATModel.ReverseReport

variable {d m n : ℕ} {Γ : SignedReports d}

theorem FullReader.star_single (E : FullReader Γ) (K : HalfReader d)
    (u : Bool) (c c' : ClausePanel d) (h : c.2=false) (h' : c'.2=true)
    (P : StarPanel d) (hy : clears P.2.2)
    {U : Set (Output d)} (hU : MeasurableSet U) :
    let F := E.childRead (canonical K) false
    (∫⁻ w,F w U ∂variablePanelMeasure d u c P) ≤
      (∫⁻ w,F w U ∂variablePanelMeasure d u c' P) + starPay K P := by
  intro F
  let _ := variablePanelMeasure_prob d u c' P
  have hc : (∫⁻ _w,starPay K P ∂variablePanelMeasure d u c' P) = starPay K P := by
    rw [lintegral_const,measure_univ,mul_one]
  rw [← hc,←lintegral_add_left (measurable_of_countable _)]
  simp only [variablePanelMeasure,lintegral_smul_measure,lintegral_sum_measure,lintegral_dirac]
  exact mul_le_mul_right ((_root_.tsum_le_tsum (α := ENNReal)) fun j=>
    (event_tv_enn _ _ hU).trans (add_le_add le_rfl (E.slot_cost K u c c' h h' P hy j))) _

def variableEnvelope (K : HalfReader d) (x : VariableLabel d) :=
  ∫⁻ z,variablePay K z ∂variableFixedCavity d x

theorem FullReader.paired_star_bound (E : FullReader Γ) (K : HalfReader d)
    (a b : SignedLiteralEdgeReport d) (hs : a.1=b.1)
    (ha : a.2.2.2=false) (hb : b.2.2.2=true)
    {x : VariableLabel d} (h₀ : edgeLastVariable d a.2=x) (h₁ : edgeLastVariable d b.2=x)
    (hx : x.2=false) (hp : variableCavityRecordLaw (variableLabelCell d x)≠0) :
    localTV (E.regenerate (canonical K) false a) (E.regenerate (canonical K) false b) ≤
      variableEnvelope K x := by
  let M := variableFixedCavity d x
  let _ : IsProbabilityMeasure M := cond_isProbabilityMeasure hp
  have he : ∀ᵐ z ∂M,z ∈ variableLabelCell d x :=
    ae_cond_mem (((measurableSet_singleton x).preimage (literalVariableLabel_measurable d)))
  have hh : ∀ᵐ z ∂M,rootWarning z.2=false → clears (variableReadPanel d z).2.2 :=
    cond_absolutelyContinuous.ae_le (clears_miss d)
  let F := E.childRead (canonical K) false
  refine tv_event_price _ _ _ fun U hU=>?_
  change (fromCountable F ∘ₘ effectiveDraw false a) U ≤
    (fromCountable F ∘ₘ effectiveDraw false b) U + _
  rw [Measure.bind_apply hU (fromCountable F).aemeasurable,
    Measure.bind_apply hU (fromCountable F).aemeasurable]
  simp only [effectiveDraw,Bool.false_eq_true,ite_false,h₀,h₁,hp,hs]
  rw [Measure.lintegral_bind (variablePanelKernel d b.1 (panelOfEdge d a.2)).aemeasurable
      (measurable_of_countable _).aemeasurable,
    Measure.lintegral_bind (variablePanelKernel d b.1 (panelOfEdge d b.2)).aemeasurable
      (measurable_of_countable _).aemeasurable,
    variableEnvelope,←lintegral_add_right _ (variablePay_meas K)]
  refine lintegral_mono_ae ?_
  filter_upwards [he,hh] with z hz hz'
  have h : literalVariableLabel d z=x := hz
  exact E.star_single K b.1 (panelOfEdge d a.2) (panelOfEdge d b.2) ha hb
    (variableReadPanel d z) (hz' ((congrArg Prod.snd h).trans hx)) hU

theorem FullReader.variable_loop (E : FullReader Γ) (K : HalfReader d)
    (a b : SignedLiteralEdgeReport d) {u : Bool} (hs : a.1=u) (ht : b.1=u)
    (ha : a.2.2.2=false) (hb : b.2.2.2=true)
    {y : BareShape d} (h₀ : edgeLastVariable d a.2=(y,false)) (h₁ : edgeLastVariable d b.2=(y,false))
    (hp : variableCavityRecordLaw (variableLabelCell d (y,false))≠0) :
    ENNReal.ofReal (gapSign (fun v=>forwardVar K v (y,false)) u) ≤
      loopError E K false a + loopError E K false b + variableEnvelope K (y,false) := by
  have h := (loop_triangle (canonical K false a) (canonical K false b)
    (E.regenerate (canonical K) false a) (E.regenerate (canonical K) false b)).trans
      (add_le_add le_rfl (E.paired_star_bound K a b (hs.trans ht.symm) ha hb h₀ h₁ rfl hp))
  have he : ENNReal.ofReal (gapSign (fun v=>forwardVar K v (y,false)) u) =
      localTV (canonical K false a) (canonical K false b) := by
    simp only [canonical,Bool.false_eq_true,ite_false,h₀,h₁,ha,hb,hs,ht]
    rfl
  rw [he]
  exact h

#print axioms FullReader.variable_loop
end Response.SATModel.ReverseReport
