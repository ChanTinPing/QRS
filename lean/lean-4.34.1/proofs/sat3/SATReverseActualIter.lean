module

public import SATReverseActualActive
@[expose] public section

/-! Iterate the same nonnegative real squared-derivative transition.
The proof does not impose a global interior assumption on constant
branches; their zero derivative makes them free in the recurrence. -/
noncomputable section
open scoped Classical ENNReal
open Set MeasureTheory Filter Response.ER Response.SAT
open Response.SATModel Response.SATModel.EnergyBridge
open Response.SATModel.EnergyBridge.LeafMobius
namespace Response.SATModel.ReverseReport

abbrev trueStep := actualSquaredPathStep Boundary.prior Boundary.rate

def trueEndWeight (η x : ℝ) := witnessWeight x + η/x

def trueStepIter (H : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => H
  | n+1 => trueStep (trueStepIter H n)

theorem trueStep_meas {H : ℝ → ℝ} (hH : Measurable H) : Measurable (trueStep H) := by
  have h : Measurable (fun p : ℝ × (UnitInterval × (UnitInterval × UnitInterval)) =>
      signedRead H p.1 p.2) := by
    unfold signedRead slopePairAt fieldU fieldV fieldC fieldW positiveSign negativeSign
      LeafMobius.slope LeafMobius.eval LeafMobius.den
    dsimp only
    fun_prop
  exact (h.stronglyMeasurable.integral_prod_right'.measurable.const_mul (2*Boundary.rate))

theorem trueEndWeight_meas (η : ℝ) : Measurable (trueEndWeight η) := by
  unfold trueEndWeight witnessWeight
  fun_prop

theorem trueEndWeight_nonneg {η : ℝ} (hη : 0≤η) {x : ℝ} (hx : x∈Ioo 0 1) :
    0≤trueEndWeight η x :=
  add_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hx.2.le)) (div_nonneg hη hx.1.le)

theorem signedRead_end_integrable (η : ℝ) {x : ℝ} (hx : x∈Ioo 0 1) :
    Integrable (signedRead (trueEndWeight η) x) (slopeSiblingLaw Boundary.prior Boundary.rate) := by
  have he : signedRead (trueEndWeight η) x =
      fun z => signedRead witnessWeight x z + η*signedRead (fun y => y⁻¹) x z := by
    funext z
    simp only [signedRead,trueEndWeight,div_eq_mul_inv]
    ring
  rw [he]
  exact (witnessRead_integrable ⟨hx.1.le,hx.2⟩).add ((originRead_integrable hx).const_mul η)

theorem trueStep_mono_on {η q : ℝ} {G : ℝ → ℝ}
    (hG : Measurable G)
    (hs : ∀ x∈Ioo (0:ℝ) 1,0≤G x ∧ G x≤q*trueEndWeight η x)
    {x : ℝ} (hx : x∈Ioo 0 1) :
    0≤trueStep G x ∧ trueStep G x≤q*trueStep (trueEndWeight η) x := by
  let μ := slopeSiblingLaw Boundary.prior Boundary.rate
  let W := trueEndWeight η
  have hs' (u d : ℝ) (he : u∈Ioo 0 1 ∨ d=0) :
      0 ≤ d^2*G u ∧ d^2*G u ≤ q*(d^2*W u) := by
    rcases he with hu | hd
    · refine ⟨mul_nonneg (sq_nonneg _) (hs u hu).1,?_⟩
      calc
        _ ≤ d^2*(q*W u) := mul_le_mul_of_nonneg_left (hs u hu).2 (sq_nonneg _)
        _ = _ := by ring
    · simp [hd]
  have he : ∀ᵐ z ∂μ,0≤signedRead G x z ∧ signedRead G x z≤q*signedRead W x z := by
    filter_upwards [actual_signs_active hx] with z hz
    have h1 := hs' _ _ hz.1
    have h2 := hs' _ _ hz.2
    refine ⟨add_nonneg h1.1 h2.1,?_⟩
    simpa only [signedRead,mul_add] using add_le_add h1.2 h2.2
  have hi : Integrable (signedRead G x) μ := by
    refine ((signedRead_end_integrable η hx).const_mul q).mono'
      (signedRead_meas hG x).aestronglyMeasurable ?_
    filter_upwards [he] with z hz
    rw [Real.norm_of_nonneg hz.1]
    exact hz.2
  have hM := integral_mono_ae hi ((signedRead_end_integrable η hx).const_mul q)
      (he.mono fun z hz => hz.2)
  rw [integral_const_mul] at hM
  have hz := integral_nonneg_of_ae (he.mono fun z hz => hz.1)
  change 0≤2*Boundary.rate*(∫ z,signedRead G x z ∂μ) ∧
    2*Boundary.rate*(∫ z,signedRead G x z ∂μ) ≤ q*(2*Boundary.rate*(∫ z,signedRead W x z ∂μ))
  have hr := mul_nonneg (show (0:ℝ)≤2 by norm_num) Boundary.rate_pos.le
  exact ⟨mul_nonneg hr hz,by
    rw [mul_left_comm q]
    exact mul_le_mul_of_nonneg_left hM hr⟩

theorem actualTwoEndIter_certified :
    ∃ η : ℝ,0<η ∧ ∀ (n : ℕ) (x : ℝ),x∈Ioo 0 1 →
      0≤trueStepIter (trueEndWeight η) n x ∧
      trueStepIter (trueEndWeight η) n x≤(999/1000:ℝ)^n*trueEndWeight η x := by
  obtain ⟨η,hη,hS⟩ := actualTwoEndStep_certified
  refine ⟨η,hη,?_⟩
  have hmeas (k : ℕ) : Measurable (trueStepIter (trueEndWeight η) k) := by
    induction k with
    | zero => exact trueEndWeight_meas η
    | succ k ih => exact trueStep_meas ih
  intro n
  induction n with
  | zero =>
      intro x hx
      exact ⟨trueEndWeight_nonneg hη.le hx,by simp [trueStepIter]⟩
  | succ n ih =>
      intro x hx
      have hp : 0≤(999/1000:ℝ)^n := pow_nonneg (by norm_num) _
      have hh := trueStep_mono_on (hmeas n) ih hx
      refine ⟨hh.1,hh.2.trans ?_⟩
      rw [pow_succ,mul_assoc]
      exact mul_le_mul_of_nonneg_left (hS x hx) hp

#print axioms trueStep_mono_on
#print axioms actualTwoEndIter_certified
end Response.SATModel.ReverseReport

