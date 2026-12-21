module

public import SATEnergyPoissonCampbellNonnegative
public import SATEnergyWholeStar
@[expose] public section

/-! Discharge the quadratic degree-tail condition for the actual two
signed Poisson arms. Selection of warning marks keeps the bare degree
law unchanged. No cutoff in the input is assumed. -/
noncomputable section
open scoped Classical ENNReal BigOperators
open MeasureTheory Finset Response.ER
namespace Response.SATModel.EnergyBridge

theorem countedDegreeNat_measurable {X : Type} [MeasurableSpace X] :
    Measurable (fun w : CountedReport X=>w.1) :=
  measurable_of_sigma_components (fun _=>measurable_const)

theorem countedPoisson_degree_lintegral {X : Type} [MeasurableSpace X]
    (μ : ProbabilityMeasure X) {d : ℝ} (hd : 0≤d) :
    (∫⁻ w : CountedReport X,(w.1:ℝ≥0∞) ∂(countedPoisson d μ).toMeasure)=ENNReal.ofReal d := by
  have h := countedPoisson_mark_lintegral μ hd (fun _=>1) measurable_const
  have he (w : CountedReport X) : countedMark (fun _ : X×CountedReport X=>1) w = (w.1:ℝ≥0∞) := by
    rcases w with ⟨k,a⟩
    cases k
    · simp [countedMark]
    · simp [countedMark,nsmul_eq_mul]
  simp_rw [he] at h
  simpa only [lintegral_one,measure_univ,mul_one] using h

theorem countedPoisson_degree_sq_lintegral {X : Type} [MeasurableSpace X]
    (μ : ProbabilityMeasure X) {d : ℝ} (hd : 0≤d) :
    (∫⁻ w : CountedReport X,(w.1:ℝ≥0∞)^2 ∂(countedPoisson d μ).toMeasure) =
      ENNReal.ofReal d * (ENNReal.ofReal d+1) := by
  let f : X×CountedReport X→ℝ≥0∞ := fun z=>(z.2.1:ℝ≥0∞)+1
  have hf : Measurable f :=
    ((measurable_of_countable (fun k : ℕ => (k:ℝ≥0∞))).comp (countedDegreeNat_measurable.comp measurable_snd)).add measurable_const
  have h := countedPoisson_mark_lintegral μ hd f hf
  have he (w : CountedReport X) : countedMark f w = (w.1:ℝ≥0∞)^2 := by
    rcases w with ⟨k,a⟩
    cases k
    · simp [countedMark]
    · simp [countedMark,f,nsmul_eq_mul,pow_two,mul_add]
  simp_rw [he] at h
  rw [h,lintegral_prod f hf.aemeasurable]
  have hM : Measurable (fun w : CountedReport X => (w.1:ℝ≥0∞)) :=
    (measurable_of_countable (fun k : ℕ => (k:ℝ≥0∞))).comp countedDegreeNat_measurable
  simp only [f,lintegral_add_left hM,lintegral_one,measure_univ,lintegral_const,mul_one]
  rw [countedPoisson_degree_lintegral μ hd]

def bareStarDegree (p : WholeStar) : ℕ := p.1.1+p.2.1

theorem bareStar_degree_sq_finite :
    (∫⁻ p,(bareStarDegree p:ℝ≥0∞)^2 ∂wholeStarLaw) ≠ ∞ := by
  let d := ENNReal.ofReal Response.SATModel.Boundary.rate
  let ν := wholeStarArm.toMeasure
  have hD : ∫⁻ w : CountedReport WholeClauseHalf,(w.1:ℝ≥0∞) ∂ν = d :=
    countedPoisson_degree_lintegral wholeChildPrior Response.SATModel.Boundary.rate_pos.le
  have hD2 : ∫⁻ w : CountedReport WholeClauseHalf,(w.1:ℝ≥0∞)^2 ∂ν = d*(d+1) :=
    countedPoisson_degree_sq_lintegral wholeChildPrior Response.SATModel.Boundary.rate_pos.le
  let f : WholeStar→ℝ≥0∞ := fun p=> (bareStarDegree p:ℝ≥0∞)^2
  have hM : Measurable (fun w : CountedReport WholeClauseHalf => (w.1:ℝ≥0∞)) :=
    (measurable_of_countable (fun k : ℕ => (k:ℝ≥0∞))).comp countedDegreeNat_measurable
  have hf₀ : Measurable (fun p : WholeStar => ((p.1.1:ℝ≥0∞)+(p.2.1:ℝ≥0∞))^2) :=
    ((hM.comp measurable_fst).add (hM.comp measurable_snd)).pow_const 2
  have hf : Measurable f := by simpa only [f,bareStarDegree,Nat.cast_add] using hf₀
  change (∫⁻ p,f p ∂ν.prod ν) ≠ ∞
  rw [lintegral_prod f hf.aemeasurable]
  have hPt (a b : CountedReport WholeClauseHalf) : f (a,b)=
      (a.1:ℝ≥0∞)^2+(2*(a.1:ℝ≥0∞))*b.1+(b.1:ℝ≥0∞)^2 := by
    simp only [f,bareStarDegree,Nat.cast_add]
    ring
  simp_rw [hPt]
  simp only [lintegral_add_right _ (hM.pow_const 2),lintegral_add_left measurable_const,
    lintegral_const_mul _ hM,lintegral_const,measure_univ,mul_one,hD,hD2]
  have hA : Measurable (fun w : CountedReport WholeClauseHalf =>
      (w.1:ℝ≥0∞)^2+(2*(w.1:ℝ≥0∞))*d) :=
    (hM.pow_const 2).add ((measurable_const.mul hM).mul measurable_const)
  rw [lintegral_add_left hA,lintegral_add_left (hM.pow_const 2),lintegral_const,
    show (∫⁻ a : CountedReport WholeClauseHalf,(2*(a.1:ℝ≥0∞))*d ∂ν) =
      (2*d)*(∫⁻ a : CountedReport WholeClauseHalf,(a.1:ℝ≥0∞) ∂ν) by
        simp_rw [mul_right_comm (2:ℝ≥0∞),lintegral_const_mul _ hM],hD,hD2,measure_univ,mul_one]
  exact ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,ENNReal.one_ne_top⟩),
      ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top⟩,
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,ENNReal.one_ne_top⟩)⟩

#print axioms countedPoisson_degree_sq_lintegral
#print axioms bareStar_degree_sq_finite
end Response.SATModel.EnergyBridge
