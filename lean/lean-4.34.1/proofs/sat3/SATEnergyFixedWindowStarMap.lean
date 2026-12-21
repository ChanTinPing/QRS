module

public import SATEnergyFixedWindowStarCash
@[expose] public section

/-! A push-forward formula tested by nonnegative functions suffices
for a real, signed and integrable conditional fee. -/
noncomputable section
open scoped Classical Topology ENNReal ProbabilityTheory
open Finset MeasureTheory ProbabilityTheory Response.SATGraph Filter Real
namespace Response.SATModel.ReverseReport.Cavity
open EnergyBridge Reveal ER WindowTrace.FixedBank.Palm
set_option maxHeartbeats 650000
set_option Elab.async false

variable {m n d : ℕ} {Γ : SignedReports d}


def fixedRead (d : ℕ) (t : PublicType) (w : Written d) : words d t :=
  fun i => if h : w.1 = t.1 then w.2 (Fin.cast h.symm i) else defaultSignedEdge d

theorem fixedRead_here (t : PublicType) (w : words d t) : fixedRead d t ⟨t.1,w⟩ = w := by
  funext j
  simp [fixedRead]

theorem mean_fee {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} [IsProbabilityMeasure μ]
    {K : Kernel X Y} [IsMarkovKernel K] {f : X × Y → ℝ}
    (hf : Measurable f) (hi : Integrable f (μ ⊗ₘ K)) :
    Integrable (fun x=>∫ y,f (x,y) ∂K x) μ := by
  exact ((Measure.integrable_compProd_iff hi.aestronglyMeasurable).mp hi).2.mono'
    hf.stronglyMeasurable.integral_kernel_prod_right'.aestronglyMeasurable
    (Eventually.of_forall fun x=> norm_integral_le_integral_norm _)

theorem paid_layer {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} [IsProbabilityMeasure μ]
    {K : Kernel X Y} [IsMarkovKernel K] (h : CountableFixed d Γ) (s : Bool) (t : PublicType)
    {c : ℝ≥0∞} (hc : c ≠ 0) (ht : c ≠ ∞)
    {a : X × Y → words d t}
    (ha : Measurable (fun x => (⟨t.1,a x⟩ : Written d)))
    (hw : ∀ F : Written d → ℝ≥0∞,
      (∑' w, wordRate d s t w * F ⟨t.1,w⟩) =
       c * ∫⁻ x,∫⁻ y, F ⟨t.1,a (x,y)⟩ ∂K x ∂μ) :
    Integrable (fun x => ∫ y,paidWord Γ s t (a (x,y)) ∂K x) μ ∧
    starCharge Γ s t = c.toReal * ∫ x, ∫ y,paidWord Γ s t (a (x,y)) ∂K x ∂μ := by
  let _ : MeasurableSingletonClass (Written d) := countedReport_singleton
  have ham : Measurable a := by
    have hz := (measurable_of_countable (fixedRead d t)).comp ha
    simpa only [Function.comp_def,fixedRead_here] using hz
  have he (w : words d t) : wordRate d s t w = c * (μ ⊗ₘ K) (a ⁻¹' {w}) := by
    let F : Written d → ℝ≥0∞ := fun z => if fixedRead d t z = w then 1 else 0
    have hx := hw F
    simp only [F,fixedRead_here,mul_ite,mul_one,mul_zero] at hx
    rw [tsum_eq_single w (fun i hi => ite_eq_right hi),ite_eq_left rfl] at hx
    refine hx.trans ?_
    have hm := (measurableSet_singleton w).preimage ham
    rw [←setLIntegral_one,←lintegral_indicator hm,Measure.lintegral_compProd (measurable_const.indicator hm)]
    rfl
  obtain ⟨hi,hr⟩ := paidWord_measure h s t hc ht ham he
  refine ⟨mean_fee (f:=fun x => paidWord Γ s t (a x)) (K:=K) (μ:=μ)
    ((measurable_of_countable (paidWord Γ s t)).comp ham) hi,?_⟩
  rw [hr,Measure.integral_compProd hi]

#print axioms paid_layer
end Response.SATModel.ReverseReport.Cavity
end
