module

public import SATReverseEntropyTailPay
public import SATReverseSignedEdgeEntropy
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
@[expose] public section

/-! Uniformly in a varying deterministic coarse report, a selected
group of vanishing actual socket intensity pays vanishing entropy.
This is the cutoff step (126) on a true fixed-depth signed port. -/
noncomputable section
open scoped Classical ENNReal Topology
open Set Filter MeasureTheory
open Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport

theorem countableSmallSubmeasure_lintegral {X : Type*} [MeasurableSpace X] [Countable X]
    [MeasurableSingletonClass X] (P : Measure X) (ν : ℕ→Measure X) (hν : ∀ n,ν n≤P)
    (f : X→ℝ≥0∞) (hf : ∀ x,f x≠∞) (hInt : (∫⁻ x,f x ∂P)≠∞)
    (h0 : Tendsto (fun n=>ν n univ) atTop (𝓝 0)) :
    Tendsto (fun n=>∫⁻ x,f x ∂ν n) atTop (𝓝 0) := by
  let F := fun n x=>f x*ν n {x}
  let G := fun x=>f x*P {x}
  have hg : (∫⁻ x,G x ∂(Measure.count : Measure X))≠∞ := by
    rw [lintegral_count]
    exact (lintegral_countable' (μ:=P) f).symm ▸ hInt
  have hlim : ∀ x,Tendsto (fun n=>F n x) atTop (𝓝 0) := by
    intro x
    have hd : Tendsto (fun n=>ν n {x}) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
        (fun _=>bot_le) (fun _=>measure_mono (subset_univ _))
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul hd (Or.inr (hf x))
  have hb : ∀ n,F n≤ᵐ[(Measure.count : Measure X)] G := fun n=>.of_forall
    (fun x=>by change f x*ν n {x}≤f x*P {x}; exact mul_le_mul_right (hν n {x}) _)
  have h := tendsto_lintegral_of_dominated_convergence (μ:=(Measure.count : Measure X))
    G (fun _=>measurable_of_countable _) hb hg (.of_forall hlim)
  have hh : Tendsto (fun n=>∑' x,F n x) atTop (𝓝 0) := by
    simpa only [lintegral_count,lintegral_zero] using h
  simpa only [F,lintegral_countable'] using hh

theorem countableEntropy_cutoff_vanishes {X : Type*} [MeasurableSpace X] [Countable X]
    [MeasurableSingletonClass X] {Y : ℕ→Type} [∀ n,MeasurableSpace (Y n)]
    [∀ n,Countable (Y n)] [∀ n,MeasurableSingletonClass (Y n)]
    (P : Measure X) [IsProbabilityMeasure P] (hH : countableEntropy P≠∞)
    (Q : ℕ→Measure X) [∀ n,IsProbabilityMeasure (Q n)] (t : ℕ→ℝ≥0∞)
    (hSub : ∀ n,t n • Q n≤P) (h0 : Tendsto t atTop (𝓝 0))
    (f : ∀ n,X→Y n) (hf : ∀ n,Measurable (f n)) :
    Tendsto (fun n=>t n * countableEntropy ((Q n).map (f n))) atTop (𝓝 0) := by
  let ν := fun n=>t n • Q n
  have hν : Tendsto (fun n=>ν n univ) atTop (𝓝 0) := by
    simpa only [ν,_root_.smul_apply,smul_eq_mul,measure_univ,mul_one] using h0
  have hI : (∫⁻ x,countableSurprisal P x ∂P)≠∞ := by
    rw [countableEntropy_eq_lintegral] at hH
    exact hH
  have hT := countableSmallSubmeasure_lintegral P ν hSub (countableSurprisal P)
    (fun _=>ENNReal.ofReal_ne_top) hI hν
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hT
    (fun _=>bot_le) (fun n=>?_ )
  by_cases ht : t n=0
  · simp [ht]
  · exact mapped_slot_group_budget P (Q n) ht (hSub n) (hf n)

theorem signedActualPort_entropy_cutoff (d : ℕ) {Y : ℕ→Type} [∀ n,MeasurableSpace (Y n)]
    [∀ n,Countable (Y n)] [∀ n,MeasurableSingletonClass (Y n)]
    (Q : ℕ→Measure (SignedLiteralEdgeReport d)) [∀ n,IsProbabilityMeasure (Q n)]
    (t : ℕ→ℝ≥0∞) (hSub : ∀ n,t n • Q n≤signedActualEdgeLaw d)
    (h0 : Tendsto t atTop (𝓝 0)) (f : ∀ n,SignedLiteralEdgeReport d→Y n)
    (hf : ∀ n,Measurable (f n)) :
    Tendsto (fun n=>t n * countableEntropy ((Q n).map (f n))) atTop (𝓝 0) := by
  let _ : IsProbabilityMeasure (signedActualEdgeLaw d) :=
    (Measure.isProbabilityMeasure_map_iff (signedActualEdgeReport_measurable d).aemeasurable).2 inferInstance
  exact countableEntropy_cutoff_vanishes (signedActualEdgeLaw d) (signedActualEdgeEntropy_finite d)
    Q t hSub h0 f hf

#print axioms countableEntropy_cutoff_vanishes
#print axioms signedActualPort_entropy_cutoff
end Response.SATModel.ReverseReport

