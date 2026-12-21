module

public import SATTaggedBudget
@[expose] public section

/-! Only the first intensity is used to interpolate the selected second
moment. The two lower approximants (the exponential chord after negation
and the square-root chord) are paid by the same affine cut. -/
noncomputable section
namespace Response.SATSign.Tagged
open Response.SAT Real Set
open Response.SATModel.Boundary (rate rate_pos)
local notation "refPrior" => Response.SATModel.Boundary.prior

theorem exp_tan {x v z : ℝ} (hz : z ≤ exp v) (hv : 0 ≤ 1+x-v) :
    z*(1+x-v) ≤ exp x := by
  refine le_trans (mul_le_mul_of_nonneg_right hz hv) ?_
  have h := mul_le_mul_of_nonneg_left (add_one_le_exp (x-v)) (exp_nonneg v)
  rw [← exp_add,show v+(x-v)=x by ring] at h
  linarith only [h]

theorem exp_chord {a A E e s x : ℝ} (ha : a < A) (hx : x ∈ Icc a A)
    (hE : exp (-a) ≤ E) (he : exp (-A) ≤ e) (hs : s*(A-a) = E-e) :
    exp (-x) ≤ E-s*(x-a) := by
  have hf (z : ℝ) : exp (-x)*((x-z)+1) ≤ exp (-z) := by
    rw [show -z = -x+(x-z) by ring,exp_add]
    exact mul_le_mul_of_nonneg_left (add_one_le_exp _) (exp_nonneg _)
  have h₁ := mul_le_mul_of_nonneg_right ((hf a).trans hE) (sub_nonneg.mpr hx.2)
  have h₂ := mul_le_mul_of_nonneg_right ((hf A).trans he) (sub_nonneg.mpr hx.1)
  apply le_of_mul_le_mul_right _ (sub_pos.mpr ha)
  linarith only [h₁,h₂,congrArg (· * (x-a)) hs]

theorem square_chord {a A m M x k v q : ℝ} (ha : a < A) (hx : x ∈ Icc a A)
    (hq : 0 ≤ q) (hm : m^2 ≤ v-a*k) (hM : M^2 ≤ v-A*k)
    (hx' : v-x*k ≤ q^2) {s : ℝ} (hs : s*(A-a) = M-m) :
    m+s*(x-a) ≤ q := by
  have h₁ := mul_le_mul_of_nonneg_right hm (sub_nonneg.mpr hx.2)
  have h₂ := mul_le_mul_of_nonneg_right hM (sub_nonneg.mpr hx.1)
  have h₃ := mul_nonneg (sq_nonneg s)
    (mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hx.2))
  have he : M = m+s*(A-a) := by linarith only [hs]
  rw [he] at h₂
  have hq' : (m+s*(x-a))^2 ≤ q^2 := by
    apply le_of_mul_le_mul_right _ (sub_pos.mpr ha)
    linarith only [h₁,h₂,mul_nonneg h₃ (sub_nonneg.mpr ha.le),
      mul_le_mul_of_nonneg_right hx' (sub_nonneg.mpr ha.le)]
  exact le_of_sq_le_sq hq' hq

theorem site_square {Γ : ChannelLaw} (hc : Calibrated refPrior Γ) :
    (0.4291990799:ℝ)^2-r Γ 1/6.40017 ≤ (mixed Γ 2 0)^2 := by
  have he : r Γ 1 = rate*(priorMean^2-(mixed Γ 2 0)^2) := by
    rw [r,highBlueR_mixed,Shape.mean hc]
    simp [Shape.prior,priorMean]
  have hz := highBlueMomentGap_nonneg Γ 1 0
  have hm : mixed Γ 1 0 = priorMean := by rw [Shape.mean hc];simp [Shape.prior,priorMean]
  unfold highBlueMomentGap at hz
  rw [hm] at hz
  have hz' : 0 ≤ priorMean^2-(mixed Γ 2 0)^2 := hz
  have h₁ := mul_le_mul_of_nonneg_right selected_warning_rate_bounds.1 hz'
  have h₂ := pow_le_pow_left₀ (by norm_num) mean_bounds.1 2
  rw [he,sub_le_comm,le_div_iff₀ (by norm_num)]
  linarith only [h₁,h₂]

theorem site_chord {Γ : ChannelLaw} (hc : Calibrated refPrior Γ)
    (hM : 0.393 ≤ mixed Γ 2 0) {a A m M s : ℝ}
    (ha : a < A) (hx : r Γ 1 ∈ Icc a A)
    (hl : m^2 ≤ (0.4291990799:ℝ)^2-a/6.40017)
    (hu : M^2 ≤ (0.4291990799:ℝ)^2-A/6.40017)
    (hs : s*(A-a) = M-m) :
    m+s*(r Γ 1-a) ≤ mixed Γ 2 0 := by
  simp only [div_eq_mul_inv] at hl hu
  have h := site_square hc
  simp only [div_eq_mul_inv] at h
  exact square_chord ha hx (le_trans (by norm_num) hM) hl hu h hs

#print axioms site_chord
#print axioms exp_chord
end Response.SATSign.Tagged