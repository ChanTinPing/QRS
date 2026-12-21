module

public import SATReverseOriginNative
public import SATEnergySquaredPathCertified
@[expose] public section

/-! The inverse-origin term is integrated against exactly the same
actual Poisson child kernel as the certified reciprocal term. -/
noncomputable section
open scoped Classical ENNReal
open Set MeasureTheory ProbabilityTheory Filter Response.ER Response.SAT
open Response.SATModel Response.SATModel.EnergyBridge
open Response.SATModel.EnergyBridge.LeafMobius
namespace Response.SATModel.ReverseReport

def signedRead (H : ℝ → ℝ) (x : ℝ)
    (z : UnitInterval × (UnitInterval × UnitInterval)) : ℝ :=
  (slopePairAt z).1.slope x^2 * H ((slopePairAt z).1.eval x) +
  (slopePairAt z).2.slope x^2 * H ((slopePairAt z).2.eval x)

theorem signedRead_meas {H : ℝ → ℝ} (hH : Measurable H) (x : ℝ) :
    Measurable (signedRead H x) := by
  unfold signedRead slopePairAt fieldU fieldV fieldC fieldW positiveSign negativeSign LeafMobius.slope LeafMobius.eval LeafMobius.den
  dsimp only
  fun_prop

theorem trueOrigin_swappedLaw :
    Measure.map Prod.swap nativeBranchLaw = slopeSiblingLaw Boundary.prior Boundary.rate := by
  unfold nativeBranchLaw slopeSiblingLaw
  rw [Measure.prod_swap]

theorem originRead_physical (x : ℝ) (t : WholeHalf × WholeHalf) :
    signedRead (fun x => x⁻¹) x (trueSibling t.2,bareRound.twoBare t.1) =
      trueOriginEnv.localRead x t := by
  change ((positiveSign (bareRound.U t.1) (bareRound.V t.1) (bareRound.C t.1)
    (bareRound.U t.2)).slope x)^2 * ((positiveSign (bareRound.U t.1) (bareRound.V t.1)
      (bareRound.C t.1) (bareRound.U t.2)).eval x)⁻¹ +
    ((negativeSign (bareRound.V t.1) (bareRound.U t.2)).slope x)^2 *
      ((negativeSign (bareRound.V t.1) (bareRound.U t.2)).eval x)⁻¹ = _
  rw [positiveSign_slope _ _ _ _ _ (true_c_balance t.1),positiveSign_eval,
    negativeSign_slope,negativeSign_eval]
  simp only [trueOriginEnv,OriginEnvironment.localRead,positiveOrigin,negativeOrigin,
    markN,div_eq_mul_inv]

theorem trueOrigin_physicalLaw :
    Measure.map (fun t : WholeHalf × WholeHalf => (trueSibling t.2,bareRound.twoBare t.1))
      trueOriginEnv.law = slopeSiblingLaw Boundary.prior Boundary.rate := by
  rw [← trueOrigin_swappedLaw,← trueOrigin_nativeLaw,Measure.map_map measurable_swap
    (bareRound.measTwoBare.prodMap trueSibling_measurable)]
  rfl

theorem originRead_integrable {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    Integrable (signedRead (fun x => x⁻¹) x) (slopeSiblingLaw Boundary.prior Boundary.rate) := by
  have hm : Measurable (fun t : WholeHalf × WholeHalf => (trueSibling t.2,bareRound.twoBare t.1)) :=
    (trueSibling_measurable.comp measurable_snd).prodMk (bareRound.measTwoBare.comp measurable_fst)
  rw [← trueOrigin_physicalLaw,integrable_map_measure (μ:=trueOriginEnv.law)
    (signedRead_meas (H:=fun x : ℝ => x⁻¹) (by fun_prop) x).aestronglyMeasurable hm.aemeasurable]
  exact (trueOriginEnv.read_integrable x ⟨hx.1,hx.2.le⟩).congr
    (Eventually.of_forall fun t => (originRead_physical x t).symm)

theorem trueOrigin_actualStep (x : ℝ) :
    trueOriginRate x = actualSquaredPathStep Boundary.prior Boundary.rate (fun x => x⁻¹) x := by
  have hm : Measurable (fun t : WholeHalf × WholeHalf => (trueSibling t.2,bareRound.twoBare t.1)) :=
    (trueSibling_measurable.comp measurable_snd).prodMk (bareRound.measTwoBare.comp measurable_fst)
  change 2*Boundary.rate*trueOriginEnv.read x =
    2*Boundary.rate*(∫ z,signedRead (fun x => x⁻¹) x z ∂slopeSiblingLaw Boundary.prior Boundary.rate)
  rw [← trueOrigin_physicalLaw,integral_map (μ:=trueOriginEnv.law) hm.aemeasurable
    (signedRead_meas (H:=fun x : ℝ => x⁻¹) (by fun_prop) x).aestronglyMeasurable]
  congr 1
  exact integral_congr_ae (Eventually.of_forall fun t => (originRead_physical x t).symm)

theorem witnessRead_integrable {x : ℝ} (hx : x∈Ico (0:ℝ) 1) :
    Integrable (signedRead witnessWeight x) (slopeSiblingLaw Boundary.prior Boundary.rate) := by
  have hR := Boundary.in_box.2.1
  let A := armPrior Boundary.rate Boundary.prior
  have hA := positive_arm_of_regular Boundary.prior Boundary.rate hR.1
  have hB : ∀ᵐ z ∂independent A A,0<z.1.val ∧ 0<z.2.val := by
    unfold independent
    exact (Measure.quasiMeasurePreserving_fst.ae hA).and (Measure.quasiMeasurePreserving_snd.ae hA)
  have he := (Measure.quasiMeasurePreserving_snd
    (μ:=Boundary.prior.toMeasure) (ν:=independent A A)).ae hB
  have hm : Measurable witnessWeight := by unfold witnessWeight; fun_prop
  refine (integrable_const (1/(1-x)*(1/(1-x)^2+1))).mono'
    (signedRead_meas hm x).aestronglyMeasurable ?_
  change ∀ᵐ z ∂Boundary.prior.toMeasure.prod (independent A A),_
  filter_upwards [he] with z hz
  have ht : signedRead witnessWeight x z=actualRelativeRead x z := by
    apply mul_left_cancel₀ (sub_pos.mpr hx.2).ne'
    exact actual_relative_pointwise hx z hz.1 hz.2
  rw [ht,Real.norm_of_nonneg (actualRelativeRead_bound hx z).1]
  exact (actualRelativeRead_bound hx z).2

/-- The original physical signed transition admits one weight controlling
both endpoints, with slack below one. -/
theorem actualTwoEndStep_certified :
    ∃ η : ℝ, 0<η ∧ ∀ x ∈ Ioo (0:ℝ) 1,
      actualSquaredPathStep Boundary.prior Boundary.rate
        (fun t => witnessWeight t + η/t) x ≤ (999/1000:ℝ)*(witnessWeight x + η/x) := by
  let S := actualSquaredPathStep Boundary.prior Boundary.rate witnessWeight
  obtain ⟨η,hη,h⟩ := actual_two_end_weight (S:=S) (q:=996/1000) (q':=999/1000)
    (by norm_num) (by norm_num) (fun x hx => by
      simpa only [S,witnessWeight,div_eq_mul_inv] using
        boundarySquaredPathStep_certified (x:=x) ⟨hx.1.le,hx.2⟩)
  refine ⟨η,hη,fun x hx => ?_⟩
  have hw := witnessRead_integrable (x:=x) ⟨hx.1.le,hx.2⟩
  have hi := originRead_integrable hx
  have he : signedRead (fun t => witnessWeight t + η/t) x =
      fun z => signedRead witnessWeight x z + η*signedRead (fun x => x⁻¹) x z := by
    funext z
    simp only [signedRead,div_eq_mul_inv]
    ring
  change 2*Boundary.rate*(∫ z,signedRead (fun t => witnessWeight t + η/t) x z ∂slopeSiblingLaw Boundary.prior Boundary.rate) ≤ _
  rw [he,integral_add hw (hi.const_mul η),integral_const_mul]
  change _ ≤ (999/1000:ℝ)*((1-x)⁻¹ + η/x)
  convert h x hx using 1
  rw [trueOrigin_actualStep]
  unfold S actualSquaredPathStep signedRead
  ring

#print axioms originRead_integrable
#print axioms trueOrigin_actualStep
#print axioms actualTwoEndStep_certified
end Response.SATModel.ReverseReport

