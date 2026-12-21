module

public import Response.ER.Low
@[expose] public section
open MeasureTheory Real
noncomputable section
namespace Response.ER

theorem exp_quarter {x : ℝ} (h : 128 ≤ x) : 16*x ≤ exp (x/4) := by
  have hx : 8 ≤ x/16 := by linarith
  have he : x/16 ≤ exp (x/16) := by linarith [add_one_le_exp (x/16)]
  have h₃ : 8^3 ≤ (x/16)^3 := by gcongr
  calc
    16*x ≤ (x/16)^4 := by
      nlinarith only [h,mul_le_mul_of_nonneg_left h₃ (show 0 ≤ x/16 by linarith)]
    _ ≤ exp (x/16)^4 := pow_le_pow_left₀ (by linarith) he _
    _ = _ := by rw [← exp_natCast_mul];congr 1;push_cast;ring

theorem cover_tail {k : ℕ} {a t : ℝ} (hk : 4 ≤ k) (hl : 128 ≤ log k)
    (ha : 0 ≤ a) (hu : a ≤ 3*log k) (ht : 0 ≤ t) (ht' : t ≤ 1/4) :
    exp a * (1-exp (-a*t))^k ≤ t^2/2 := by
  have hx : (4:ℝ) ≤ k := by exact_mod_cast hk
  have hp : 0 < (k:ℝ) := by linarith
  let p := exp (-a*t)
  have h₁ : 0 ≤ 1-p := sub_nonneg.mpr (exp_le_one_iff.mpr (by nlinarith))
  have h₂ : 1-p ≤ a*t := by unfold p; linarith [add_one_le_exp (-a*t)]
  have h₃ : 1-p ≤ exp (-p) := by linarith [add_one_le_exp (-p)]
  have h₄ : 8*log k ≤ ((k-2:ℕ):ℝ) * p := by
    have e : exp (log k/4) ≤ (k:ℝ)*p := by
      calc
        _ ≤ exp (log k + -a*t) := exp_le_exp.mpr (by nlinarith)
        _ = _ := by rw [exp_add,exp_log hp]
    rw [Nat.cast_sub (by omega : 2 ≤ k),Nat.cast_ofNat]
    have ep : 0 ≤ p := (exp_pos _).le
    nlinarith [exp_quarter hl]
  have h₅ : (1-p)^(k-2) ≤ exp (-(8*log k)) := by
    apply (pow_le_pow_left₀ h₁ h₃ _).trans
    rw [← exp_natCast_mul]
    exact exp_le_exp.mpr (by linarith)
  have h₆ : exp a * a^2 * exp (-(8*log k)) ≤ 1/2 := by
    have h : a ≤ exp (log k) := by
      have hx' := log_le_sub_one_of_pos (sqrt_pos.mpr hp)
      rw [log_sqrt hp.le] at hx'
      rw [exp_log hp]
      nlinarith [sq_sqrt hp.le]
    calc
      _ ≤ exp (3*log k) * exp (log k)^2 * exp (-(8*log k)) := by gcongr
      _ = exp (-(3*log k)) := by
        rw [sq,← exp_add,← exp_add,← exp_add];congr 1;ring
      _ ≤ 1/2 := by
        rw [exp_neg,← one_div]
        exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp (3*log k)])
  change exp a * (1-p)^k ≤ _
  calc
    _ = exp a * ((1-p)^2 * (1-p)^(k-2)) := by
      rw [← pow_add,Nat.add_sub_of_le (show 2 ≤ k by omega)]
    _ ≤ exp a * ((a*t)^2 * exp (-(8*log k))) := by gcongr
    _ = (exp a * a^2 * exp (-(8*log k))) * t^2 := by ring
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right h₆ (sq_nonneg t)]

theorem low_nonnegative {k : ℕ} {d : ℝ} (hk : 4 ≤ k) (hl : 128 ≤ log k)
    (lo : (2*(k:ℝ)-1)*log k-2 ≤ d) (hi : d ≤ (2*(k:ℝ)-1)*log k)
    (P : Law) (ht : 1-wild P ≤ 1/4) : 0 ≤ phi k d P := by
  have hx : (4:ℝ) ≤ k := by exact_mod_cast hk
  have hp : 0 < (k:ℝ) := by linarith
  have hd : (k:ℝ) ≤ d := by nlinarith
  have hd' := hp.trans_le hd
  have hm : 0 < (k:ℝ)-1 := by linarith
  have ha : d/((k:ℝ)-1) ≤ 3*log k := by rw [div_le_iff₀ hm];nlinarith
  have hw : wild P ≤ 1 := by
    have h : Integrable (fun u : UnitInterval => u.val) P.toMeasure :=
      continuous_subtypeVal.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    simpa [wild] using (integral_mono h (integrable_const (1:ℝ)) (fun u => u.property.2))
  have hb := cover_tail hk hl (by positivity) ha (sub_nonneg.mpr hw) ht
  have hk' : 2 ≤ k := by omega
  have h1 := vertex_low hk' hd'.le P
  have h2 := mul_le_mul_of_nonneg_left (energy_lower hk' P) (show 0 ≤ d/2 by positivity)
  have h3 : (1-wild P)^2/2 ≤ d/2*((1-wild P)^2/k) := by
    rw [← mul_div_assoc,le_div_iff₀ hp]
    nlinarith only [mul_le_mul_of_nonneg_right hd (sq_nonneg (1-wild P))]
  have he : phi k d P = vertex k d P + d / 2 * energy k P P := by
    unfold phi energy
    rw [integral_neg,mul_neg,← sub_eq_add_neg]
    rfl
  rw [he]
  linarith only [h1,h2,h3,hb]
end Response.ER
