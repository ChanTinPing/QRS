module

public import Response.ER.Palette
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
@[expose] public section
open Real
noncomputable section
namespace Response.ER.Probe
variable {x : ℝ} {J Y : Type} [Fintype J] [Fintype Y]

theorem ready {t p q : ℕ} (hx : 18 ≤ x) (ht : (t:ℝ) = x^480)
    (hl : log (4*t) ≤ x) (he : 2*q+p+4 = 480)
    (hj : (Fintype.card J:ℝ) ≤ x) (hy : (Fintype.card Y:ℝ) ≤ 2*x^p)
    {S : ℝ} (hs : exp (-x)/9 ≤ S) :
    Ready J Y t S (x^q)⁻¹ := by
  let N := Fintype.card (J × Y)
  have hx' : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have ht' : 0 < (t:ℝ) := by rw [ht]; positivity
  have hN : (N:ℝ) ≤ 2*x^(p+1) := by
    unfold N
    rw [Fintype.card_prod,Nat.cast_mul]
    apply (mul_le_mul hj hy (by positivity) hx0.le).trans
    rw [pow_succ]; exact le_of_eq (by ring)
  have hNt : 2*(N:ℝ) ≤ (t:ℝ) := by
    have hp : 4*x^(p+1) ≤ x^(p+2) := by
      rw [pow_succ _ (p+1),mul_comm (x^(p+1))]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    rw [ht]
    exact le_trans (by linarith : 2*(N:ℝ) ≤ x^(p+2))
      (pow_le_pow_right₀ hx' (by omega))
  have hn : N < t := by exact_mod_cast (by linarith : (N:ℝ) < t)
  let b := t-N
  have hb : t = b+N := (Nat.sub_add_cancel hn.le).symm
  have hb' : (t:ℝ) ≤ 2*b := by
    have hf : (t:ℝ) = b+N := by exact_mod_cast hb
    linarith
  have hv : 4*x^(p+2) ≤ ((x^q)⁻¹)^2 * b := by
    have hk : 8*x^(p+2) ≤ x^(p+4) := by
      rw [show p+4 = p+2+2 by omega,pow_add x (p+2),mul_comm (x^(p+2))]
      have he : 8 ≤ x^2 := by nlinarith only [hx, sq_nonneg (x - 18)]
      exact mul_le_mul_of_nonneg_right he (pow_nonneg hx0.le _)
    have hq : (t:ℝ) = (x^q)^2*x^(p+4) := by
      rw [ht,← pow_mul,← pow_add,show q*2+(p+4)=480 by omega]
    rw [inv_pow,inv_mul_eq_div]
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith only [hb',hq,mul_le_mul_of_nonneg_left hk (sq_nonneg (x^q))]
  have hm : (N:ℝ)*log (4*t) ≤ 2*x^(p+2) := by
    apply (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg N)).trans
    apply (mul_le_mul_of_nonneg_right hN hx0.le).trans_eq
    rw [mul_assoc,pow_succ _ (p+1)]
  refine ⟨by positivity,b,by omega,hb,?_⟩
  apply le_trans _ hs
  apply (le_div_iff₀ (by norm_num : (0:ℝ) < 9)).mpr
  have hw : (4*t:ℝ)^N = exp (N*log (4*t)) := by rw [exp_natCast_mul,exp_log (by positivity)]
  rw [hw]
  have hk : 18 ≤ exp x := by linarith [add_one_le_exp x]
  calc
    _ = 18 * (exp (-((x^q)⁻¹)^2 * b) * exp (N*log (4*t))) := by ring
    _ ≤ exp x * (exp (-((x^q)⁻¹)^2 * b) * exp (N*log (4*t))) :=
      mul_le_mul_of_nonneg_right hk (by positivity)
    _ ≤ exp (-x) := by
      rw [← exp_add,← exp_add,exp_le_exp]
      have hm' : x ≤ x^(p+2) := le_self_pow₀ hx' (by omega)
      linarith
theorem width {p : ℕ} (hx : 1 ≤ x) :
    let K := ⌈x^p⌉₊
    0 < K ∧ x^p ≤ (Fintype.card (Fin K):ℝ) ∧ (Fintype.card (Fin K):ℝ) ≤ 2*x^p := by
  simp only [Fintype.card_fin]
  have h := one_le_pow₀ (n := p) hx
  exact ⟨Nat.ceil_pos.mpr (by linarith),Nat.le_ceil _,by linarith [Nat.ceil_lt_add_one (show 0 ≤ x^p by linarith)]⟩

theorem rate_le {p : ℕ} (hx : 1 ≤ x) (hj : (Fintype.card J:ℝ) ≤ x)
    (hy : x^(p+1) ≤ (Fintype.card Y:ℝ)) :
    rate J Y ≤ (x^p)⁻¹ := by
  have hx0 : 0 < x := by linarith
  unfold rate
  apply (mul_le_mul hj (one_div_le_one_div_of_le (by positivity : 0 < x^(p+1)) hy |>
      (fun h => by simpa only [one_div] using h) : (Fintype.card Y:ℝ)⁻¹ ≤ (x^(p+1))⁻¹) (by positivity) hx0.le).trans
  apply le_of_eq
  rw [pow_succ]
  field_simp

theorem improve {X C : Type} [Fintype X] [DecidableEq J] {μ : Law X}
    {r t : ℕ} {S A B : ℝ} (h : Mass μ J C t r S A) (hab : A ≤ B) : Mass μ J C t r S B :=
  fun T F g hT hF hg hf => (h T F g hT hF hg hf).trans hab

end Response.ER.Probe
