module

public import SATEnergyCountedPoisson
@[expose] public section

/-! Nonnegative Campbell formula for the actual ordered Poisson arm.
It retains the marked proposal and all unmarked child reports. -/
noncomputable section
open scoped Classical ENNReal BigOperators
open MeasureTheory Finset Response.ER Response.SATModel
namespace Response.SATModel.EnergyBridge

variable {X : Type} [MeasurableSpace X] (μ : ProbabilityMeasure X)

def countedMark (f : X × CountedReport X → ℝ≥0∞) : CountedReport X → ℝ≥0∞
  | ⟨0,_⟩ => 0
  | ⟨n+1,a⟩ => ∑ j : Fin (n+1), f (a j,⟨n,Fin.removeNth j a⟩)

theorem fixed_countedMark_lintegral (f : X × CountedReport X → ℝ≥0∞)
    (hf : Measurable f) (n : ℕ) :
    (∫⁻ a,countedMark f ⟨n+1,a⟩ ∂piReport μ.toMeasure (n+1)) =
      ((n+1 : ℕ) : ℝ≥0∞) * (∫⁻ a : X×(Fin n → X),f (a.1,⟨n,a.2⟩)
        ∂μ.toMeasure.prod (piReport μ.toMeasure n)) := by
  let g := fun a : X × (Fin n → X) => f (a.1,⟨n,a.2⟩)
  have hg : Measurable g := hf.comp (measurable_id.prodMap (measurable_sigma_mk_of n))
  have hs (j : Fin (n+1)) :
      MeasurePreserving (fun a : Fin (n+1) → X => (a j,Fin.removeNth j a))
        (piReport μ.toMeasure (n+1)) (μ.toMeasure.prod (piReport μ.toMeasure n)) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ.toMeasure) j
  change (∫⁻ a,∑ j : Fin (n+1),g (a j,Fin.removeNth j a) ∂piReport μ.toMeasure (n+1))=_
  rw [lintegral_finsetSum Finset.univ (f:=fun j a => g (a j,Fin.removeNth j a))
    (fun i _ => hg.comp (hs i).measurable)]
  have he (j : Fin (n+1)) :
      (∫⁻ a,g (a j,Fin.removeNth j a) ∂piReport μ.toMeasure (n+1)) =
        ∫⁻ a,g a ∂μ.toMeasure.prod (piReport μ.toMeasure n) := by
    exact (hs j).lintegral_comp hg
  simp_rw [he]
  simp [g]

theorem countedMark_measurable (f : X × CountedReport X → ℝ≥0∞) (hf : Measurable f) :
    Measurable (countedMark f) := by
  apply measurable_of_sigma_components
  intro n
  cases n with
  | zero => exact measurable_const
  | succ n =>
    apply Finset.measurable_sum
    intro j _
    have hm : Measurable (fun a : Fin (n+1)→X => (a j,Fin.removeNth j a)) :=
      (measurable_pi_apply j).prodMk (Measurable.of_eval (fun i => measurable_pi_apply (j.succAbove i)))
    exact (hf.comp (measurable_id.prodMap (measurable_sigma_mk_of n))).comp hm

theorem countedPoisson_lintegral (d : ℝ) (f : CountedReport X → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ p,f p ∂(countedPoisson d μ).toMeasure) =
      ∑' k, ENNReal.ofReal (poissonMass (max d 0) k) *
        (∫⁻ a : Fin k → X,f ⟨k,a⟩ ∂piReport μ.toMeasure k) := by
  change (∫⁻ p,f p ∂Measure.sum (fun k =>
    ENNReal.ofReal (poissonMass (max d 0) k) • (arityLayer μ k).toMeasure))=_
  rw [lintegral_sum_measure]
  congr 1
  funext k
  rw [lintegral_smul_measure]
  change _*(∫⁻ p,f p ∂Measure.map (Sigma.mk k) (piReport μ.toMeasure k))=_
  rw [lintegral_map hf (measurable_sigma_mk_of k)]

theorem countedPoisson_mark_lintegral {d : ℝ} (hd : 0≤d)
    (f : X × CountedReport X → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ p,countedMark f p ∂(countedPoisson d μ).toMeasure) =
      ENNReal.ofReal d * (∫⁻ z,f z ∂μ.toMeasure.prod (countedPoisson d μ).toMeasure) := by
  rw [countedPoisson_lintegral μ d (countedMark f) (countedMark_measurable f hf),max_eq_left hd]
  rw [tsum_eq_zero_add' (CompleteLattice.summable (α := ℝ≥0∞))]
  have h0 : (∫⁻ a : Fin 0→X,countedMark f ⟨0,a⟩ ∂piReport μ.toMeasure 0)=0 := by
    change (∫⁻ _ : Fin 0→X,0 ∂piReport μ.toMeasure 0)=0
    simp
  rw [h0,mul_zero,zero_add]
  simp_rw [fixed_countedMark_lintegral μ f hf,← mul_assoc]
  have hShift (n : ℕ) : ENNReal.ofReal (poissonMass d (n+1)) * ((n+1 : ℕ) : ℝ≥0∞) =
      ENNReal.ofReal d * ENNReal.ofReal (poissonMass d n) := by
    change ENNReal.ofReal (poissonWeight d (n+1)) * ((n+1 : ℕ) : ℝ≥0∞) =
      ENNReal.ofReal d * ENNReal.ofReal (poissonWeight d n)
    rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (poisson_nonneg hd _),
      ← ENNReal.ofReal_mul hd]
    exact congrArg ENNReal.ofReal (poisson_succ d n)
  simp_rw [hShift,mul_assoc]
  rw [ENNReal.tsum_mul_left]
  congr 1
  have hProd := lintegral_prod f hf.aemeasurable
    (μ:=μ.toMeasure) (ν:=(countedPoisson d μ).toMeasure)
  rw [hProd]
  simp_rw [countedPoisson_lintegral μ d (fun p => f (_,p))
    (hf.comp measurable_prodMk_left), max_eq_left hd]
  rw [lintegral_tsum]
  · congr 1
    funext n
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    congr 1
    exact lintegral_prod (fun a : X × (Fin n→X) => f (a.1,⟨n,a.2⟩))
      (hf.comp (measurable_id.prodMap (measurable_sigma_mk_of n))).aemeasurable
  · intro n
    exact (measurable_const.mul ((hf.comp (measurable_id.prodMap (measurable_sigma_mk_of n))).lintegral_prod_right')).aemeasurable

#print axioms countedPoisson_lintegral
#print axioms countedPoisson_mark_lintegral
end Response.SATModel.EnergyBridge
