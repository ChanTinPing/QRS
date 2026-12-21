module

public import SATEnergyPoissonCampbellNonnegative
public import SATEnergyActualSlotLayerAE
@[expose] public section

/-! Ordered Campbell retains the selected address. Under the size bias,
the remaining arm still has its original Poisson law and the address
inside the restored arm is uniform conditional on its new size. Tests
may inspect the address as well as the entire remaining ordered list. -/
noncomputable section
open scoped Classical ENNReal BigOperators
open MeasureTheory Finset Response.ER Response.SATModel
namespace Response.SATModel.EnergyBridge

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]

theorem fixed_namedPoisson_layer (μ : ProbabilityMeasure X) (τ : Measure Y) [SFinite τ]
    (n : ℕ) (F : Fin (n+1) → ((X×(Fin n→X))×Y)→ℝ≥0∞)
    (hF : ∀ j,Measurable (F j)) :
    (∫⁻ w,∑ j : Fin (n+1),F j ((w.1 j,Fin.removeNth j w.1),w.2)
        ∂(piReport μ.toMeasure (n+1)).prod τ) =
      ∫⁻ w,∑ j : Fin (n+1),F j w ∂(μ.toMeasure.prod (piReport μ.toMeasure n)).prod τ := by
  have hP (j : Fin (n+1)) : MeasurePreserving
      (fun w : (Fin (n+1)→X)×Y=>((w.1 j,Fin.removeNth j w.1),w.2))
      ((piReport μ.toMeasure (n+1)).prod τ) ((μ.toMeasure.prod (piReport μ.toMeasure n)).prod τ) :=
    measurePreserving_pair (piReport_chosenSlot μ.toMeasure j) (MeasurePreserving.id τ)
  let G := fun (j : Fin (n+1)) (w : (Fin (n+1)→X)×Y) => F j ((w.1 j,Fin.removeNth j w.1),w.2)
  have hG (j : Fin (n+1)) : Measurable (G j) := (hF j).comp (hP j).measurable
  change (∫⁻ w,∑ j : Fin (n+1),G j w ∂(piReport μ.toMeasure (n+1)).prod τ)=_
  rw [lintegral_finsetSum univ (f:=G) (fun j _=>hG j),
    lintegral_finsetSum univ (f:=F) (fun j _=>hF j)]
  exact Finset.sum_congr rfl (fun j _=>(hP j).lintegral_comp (hF j))

theorem ordered_namedPoisson_sum (μ : ProbabilityMeasure X) (τ : Measure Y) [SFinite τ]
    (d : ℝ) (hd : 0≤d) (F : (n : ℕ)→Fin (n+1)→((X×(Fin n→X))×Y)→ℝ≥0∞)
    (hF : ∀ n j,Measurable (F n j)) :
    (∑' n : ℕ, ENNReal.ofReal (Response.ER.poissonMass d (n+1)) *
      ∫⁻ w,∑ j : Fin (n+1),F n j ((w.1 j,Fin.removeNth j w.1),w.2)
        ∂(piReport μ.toMeasure (n+1)).prod τ) =
      ENNReal.ofReal d * (∑' n : ℕ,ENNReal.ofReal (Response.ER.poissonMass d n) *
        (((n+1:ℕ):ℝ≥0∞)⁻¹*(∫⁻ w,∑ j : Fin (n+1),F n j w
          ∂(μ.toMeasure.prod (piReport μ.toMeasure n)).prod τ))) := by
  rw [← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro n
  rw [fixed_namedPoisson_layer μ τ n (F n) (hF n),← mul_assoc,← mul_assoc]
  have hc :
      ENNReal.ofReal (Response.ER.poissonMass d (n+1)) * ((n+1:ℕ):ℝ≥0∞) =
      ENNReal.ofReal d * ENNReal.ofReal (Response.ER.poissonMass d n) := by
    change ENNReal.ofReal (poissonWeight d (n+1))*((n+1:ℕ):ℝ≥0∞)=
      ENNReal.ofReal d*ENNReal.ofReal (poissonWeight d n)
    rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (poisson_nonneg hd _),← ENNReal.ofReal_mul hd]
    exact congrArg ENNReal.ofReal (poisson_succ d n)
  rw [← hc,mul_assoc (ENNReal.ofReal (Response.ER.poissonMass d (n+1))),
    ENNReal.mul_inv_cancel (by positivity) (by simp),mul_one]

#print axioms fixed_namedPoisson_layer
#print axioms ordered_namedPoisson_sum
end Response.SATModel.EnergyBridge
