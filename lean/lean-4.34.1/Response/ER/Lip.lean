module

public import Response.ER.Occupancy
public import Response.ER.Variation
@[expose] public section
open Finset
noncomputable section
namespace Response.ER
variable {k : ℕ}
def two (s : State k) : ℝ := if s.card = 2 then 1 else 0

theorem many_erase (s : State k) :
    (∑ c, many (s.erase c)) = k * many s - 2 * two s := by
  have e (c : Fin k) : many (s.erase c) =
      many s - (if c ∈ s then two s else 0) := by
    by_cases hc : c ∈ s
    · rw [ite_eq_left hc, many,card_erase_of_mem hc]
      unfold many two
      split_ifs <;> norm_num <;> omega
    · rw [ite_eq_right hc,erase_eq_of_notMem hc,sub_zero]
  simp only [e,sum_sub_distrib,sum_ite_mem,univ_inter,sum_const,nsmul_eq_mul,card_univ,
    Fintype.card_fin]
  by_cases h : s.card = 2 <;> simp [two,h]

theorem many_response (hk : 2 ≤ k) (us : List ℝ) (u : ℝ) :
    Y k (u::us) = Y k us - 2*(1-u)/k * eval us (@two k) := by
  have hp : (k:ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have e : step u (@many k) =
      fun s => 1 * many s + (-(2*(1-u)/k)) * two s := by
    funext s
    rw [step,many_erase]
    field_simp
    ring
  unfold Y
  rw [eval,e,linear]
  ring

theorem fraction_bound {z y c zu zv yu yv k u v : ℝ}
    (hk : 3 ≤ k) (hz : 0 < z) (hy : 0 ≤ y) (hyz : y ≤ z)
    (hc : 0 ≤ c) (hcy : c ≤ y) (hu : 0 ≤ u) (hv : 0 ≤ v) (hv' : v ≤ 1)
    (e₁ : zu = (1-(1-u)/k)*z + (1-u)/k*y)
    (e₂ : zv = (1-(1-v)/k)*z + (1-v)/k*y)
    (e₃ : yu = y - 2*(1-u)/k*c) (e₄ : yv = y - 2*(1-v)/k*c)
    (hu' : u ≤ 1) :
    |yu/zu-yv/zv| ≤ (6/k * (y/z)) * |u-v| := by
  have hp : 0 < k := by linarith
  have hu₀ : 2/3*z ≤ zu := by
    rw [e₁]
    have := (div_le_iff₀ hp).mpr (by linarith : 1-u ≤ 1/3*k)
    nlinarith [mul_nonneg (div_nonneg (sub_nonneg.mpr hu') hp.le) hy]
  have hv₀ : 2/3*z ≤ zv := by
    rw [e₂]
    have := (div_le_iff₀ hp).mpr (by linarith : 1-v ≤ 1/3*k)
    nlinarith [mul_nonneg (div_nonneg (sub_nonneg.mpr hv') hp.le) hy]
  have pu : 0 < zu := by linarith
  have pv : 0 < zv := by linarith
  have h₁ : yv ≤ y := by rw [e₄]; exact sub_le_self _ (by have := sub_nonneg.mpr hv'; positivity)
  have h₂ : 0 ≤ yv := by
    rw [e₄]
    have := (div_le_iff₀ hp).mpr (by linarith : 2*(1-v) ≤ 1*k)
    nlinarith
  have h3 : |2*c - yv/zv*(z-y)| ≤ 2*y := by
    rw [abs_le]
    have hb : yv/zv*z ≤ 2*y := by
      rw [div_mul_eq_mul_div, div_le_iff₀ pv]
      nlinarith
    have hn := div_nonneg h₂ pv.le
    constructor <;> nlinarith
  have he : yu/zu-yv/zv = ((u-v)/k)*(2*c - yv/zv*(z-y))/zu := by
    have hu₁ : yu-yv = ((u-v)/k)*2*c := by rw [e₃,e₄];ring
    have hu₂ : zu-zv = ((u-v)/k)*(z-y) := by rw [e₁,e₂];ring
    rw [show yu = yv + (u-v)/k*2*c by linarith]
    field_simp
    have tmp : k*(zu-zv) = (u-v)*(z-y) := by rw [hu₂];field_simp
    nlinarith only [congrArg (fun x => yv*x) tmp]
  rw [he,abs_div,abs_mul,abs_div,abs_of_pos hp,abs_of_pos pu]
  refine le_trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left h3 (div_nonneg (abs_nonneg _) hp.le)) pu.le) ?_
  field_simp
  nlinarith only [mul_nonneg (mul_nonneg (abs_nonneg (u-v)) hy)
    (show 0 ≤ 6*zu-2*z by linarith)]

theorem letter_lipschitz (hk : 3 ≤ k) (us : List ℝ)
    (h : ∀ x ∈ us, 0 ≤ x ∧ x ≤ 1) (u v : UnitInterval) :
    |beta k (u.val::us) - beta k (v.val::us)| ≤
      (6 / (k:ℝ) * (((k:ℝ)-1) * avoiding k 1 us)) * |u.val-v.val| := by
  have hk₂ : 2 ≤ k := by omega
  have hz : 0 < Z k us :=
    lt_of_lt_of_le (pow_pos (base_pos hk₂) _) (lower hk₂ _ h)
  obtain ⟨hy,hyz,_⟩ := bounds hk₂ us h
  have hc : 0 ≤ eval us (@two k) := by
    apply (normalize hk₂ us 0).symm.le.trans
    apply eval_mono us h
    intro s; unfold two; split <;> norm_num
  have hcy : eval us (@two k) ≤ Y k us := by
    apply eval_mono us h
    intro s
    unfold two many
    split_ifs <;> norm_num
    omega
  exact (fraction_bound (by exact_mod_cast hk : (3:ℝ) ≤ k) hz hy hyz hc hcy
    u.property.1 v.property.1 v.property.2 (response hk₂ us _) (response hk₂ us _)
    (many_response hk₂ us _) (many_response hk₂ us _) u.property.2).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (beta_upper hk₂ us h) (by positivity)) (abs_nonneg _))
end Response.ER
