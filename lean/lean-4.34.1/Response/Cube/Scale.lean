module

public import Response.Cube.Powers
public import Mathlib.Analysis.Complex.ExponentialBounds
@[expose] public section

noncomputable section
open Filter
namespace Response.Cube
set_option maxHeartbeats 1800000

def base (d : ℕ) := Real.exp (Real.log d / 3000)
def radius (d : ℕ) := Real.exp ((2*Real.log d + Real.log (Real.log d))/3)
def star (K : ℝ) (d : ℕ) := ⌈K*radius d⌉₊

theorem base_tends : Tendsto base atTop atTop := by
  exact Real.tendsto_exp_atTop.comp
    ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const (by norm_num))

theorem base_pow {d : ℕ} (hd : 0 < (d:ℝ)) : (d:ℝ) = base d ^ 3000 := by
  unfold base
  rw [← Real.exp_natCast_mul]
  norm_num
  rw [show (3000:ℝ) * (Real.log d/3000) = Real.log d by ring,Real.exp_log hd]

theorem radius_cube {d : ℕ} (hd : 0 < (d:ℝ)) (hl : 0 < Real.log d) :
    radius d ^ 3 = (d:ℝ)^2 * Real.log d := by
  unfold radius
  rw [← Real.exp_natCast_mul]
  norm_num
  rw [show (3:ℝ)*((2*Real.log d + Real.log (Real.log d))/3) =
      2*Real.log d + Real.log (Real.log d) by ring,Real.exp_add,two_mul,Real.exp_add,
      Real.exp_log hd, Real.exp_log hl,sq]

theorem radius_bounds (K : ℝ) (hK : 1 ≤ K) :
    ∀ᶠ d : ℕ in atTop, base d ^ 2000 ≤ radius d ∧
      radius d ≤ (star K d : ℝ) ∧
      (star K d : ℝ) ≤ (K+1)*radius d ∧ (star K d : ℝ) ≤ base d ^ 2001 := by
  filter_upwards [base_tends.eventually (eventually_ge_atTop 32),
    base_tends.eventually (eventually_ge_atTop (3000*(K+1)^3)),
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 1),
    eventually_gt_atTop 0] with d hx hc hl hd
  change (1:ℝ) ≤ Real.log d at hl
  have h : 1 ≤ base d := by linarith
  have hp : 0 < base d := by linarith
  have hp' : 0 < K := by linarith
  have h0 : 0 < (d:ℝ) := by exact_mod_cast hd
  have hcub := radius_cube h0 (by linarith)
  have hd' := base_pow h0
  have low : base d ^ 2000 ≤ radius d := by
    apply le_of_pow_le_pow_left₀ (n:=3) (by decide) (by unfold radius; positivity)
    rw [hcub, ← pow_mul]
    exact le_trans (by rw [hd',← pow_mul] : base d ^ (2000*3) ≤ (d:ℝ)^2)
      (le_mul_of_one_le_right (by positivity) hl)
  have hr : 1 ≤ radius d := (one_le_pow₀ h).trans low
  have hpos : 0 < radius d := by linarith
  have high : (star K d:ℝ) ≤ (K+1)*radius d := by
    unfold star
    linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ K*radius d)]
  refine ⟨low,(le_mul_of_one_le_left hpos.le hK).trans (Nat.le_ceil _),high,high.trans ?_⟩
  have log : Real.log d ≤ 3000*base d := by
    have l := Real.log_le_self hp.le
    have e : Real.log (base d) = Real.log d / 3000 := Real.log_exp _
    linarith
  apply le_of_pow_le_pow_left₀ (n:=3) (by decide) (by positivity)
  rw [mul_pow,hcub]
  calc
    _ ≤ (K+1)^3 * ((base d ^ 3000)^2 * (3000*base d)) := by gcongr; exact hd'.le
    _ = (3000*(K+1)^3) * base d ^ 6001 := by ring
    _ ≤ base d * base d ^ 6001 := by gcongr
    _ = base d ^ 6002 := by ring
    _ ≤ _ := by rw [← pow_mul]; exact pow_le_pow_right₀ h (by decide)

theorem enough_trials {d : ℕ} {K c τ b : ℝ} (hd : 0 < (d:ℝ)) (hl : 0 < Real.log d)
    (hc : 0 < c) (large : 128 ≤ K*c^2)
    (low : c*radius d ≤ d*(τ*b))
    (ht : 8 ≤ (star K d:ℝ)) (hp : 0 < τ) (hb : 0 ≤ b) (hu : b ≤ 1) :
    ((star K d:ℝ)+2)*Real.log d ≤ trials (star K d)*((τ*b)^2/2) ∧
    ((star K d:ℝ)+2)*Real.log d ≤ (2*Real.log 2-1)*trials (star K d)*τ^2 := by
  let t := star K d
  have h0 : 0 ≤ radius d := (Real.exp_pos _).le
  have h1 : K*radius d ≤ (t:ℝ) := Nat.le_ceil _
  have h2 : 128*Real.log d ≤ t*(τ*b)^2 := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hd)
    calc
      _ ≤ (d:ℝ)^2 * (K*c^2 * Real.log d) := by gcongr
      _ = K*radius d*(c*radius d)^2 := by
        linear_combination -(K*c^2)*radius_cube hd hl
      _ ≤ t*((d:ℝ)*(τ*b))^2 := by gcongr
      _ = _ := by ring
  have h3 : ((t:ℝ)+2)*Real.log d ≤ (trials t:ℝ)*(τ*b)^2/4 := by
    calc
      _ ≤ 2*t*Real.log d := by gcongr; dsimp [t]; linarith
      _ ≤ (t:ℝ)^2/16*(τ*b)^2/4 := by
        linarith [mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ (t:ℝ))]
      _ ≤ _ := by gcongr; exact (trial_limits ht).1
  constructor
  · exact h3.trans (by linarith [show 0 ≤ (trials t:ℝ)*(τ*b)^2 by positivity])
  · apply h3.trans
    rw [show (trials t:ℝ)*(τ*b)^2 / 4 = (1/4:ℝ)*trials t*(τ*b)^2 by ring]
    have h4 : (1:ℝ)/4 ≤ 2*Real.log 2-1 := by linarith [Real.log_two_gt_d9]
    have h5 : τ*b ≤ τ := mul_le_of_le_one_right hp.le hu
    gcongr

theorem match_scale {d : ℕ} {τ b c C K : ℝ}
    (hc : 0 < c) (hx : 32 ≤ base d) (hc' : 2/c ≤ base d)
    (hd : 0 < (d:ℝ)) (ht : 0 < τ) (hu : τ ≤ 1/(base d)^999) (hb : 0 ≤ b)
    (lo : base d ^ 2000 ≤ radius d)
    (lim : (star K d:ℝ) ≤ (K+1)*radius d)
    (left : c * radius d ≤ d * (τ*b)) (right : (d:ℝ) * (τ*b) ≤ C*radius d) :
    let μ := edges d * (τ*b)
    1/(base d)^2 ≤ b ∧ (2:ℝ)^d ≤ μ ∧ (c/4) * scale d ≤ μ/2 ∧
      2*μ + (2:ℝ)^d * star K d + μ ≤ (2*C+K+c+2)*scale d := by
  intro μ
  have h : 1 ≤ base d := by linarith
  have hp : 0 < base d := by linarith
  have l : base d ≤ radius d :=
    le_trans (by simpa using pow_le_pow_right₀ h (show (1:ℕ) ≤ 2000 by decide)) lo
  have x := (div_le_iff₀ hc).mp hc'
  have z : 2 ≤ (d:ℝ)*(τ*b) := by
    linarith [mul_le_mul_of_nonneg_left l hc.le]
  have eq : 2*μ = (2:ℝ)^d * ((d:ℝ)*(τ*b)) := by
    unfold μ
    linear_combination (τ*b)*edges_eq d
  have lower : (2:ℝ)^d ≤ μ := by
    linarith [mul_le_mul_of_nonneg_left z (by positivity : 0 ≤ (2:ℝ)^d)]
  have sl : c*scale d ≤ 2*μ := by
    change c*((2:ℝ)^d * radius d) ≤ _
    linarith [mul_le_mul_of_nonneg_left left (by positivity : 0 ≤ (2:ℝ)^d)]
  have sr : 2*μ ≤ C*scale d := by
    change _ ≤ C*((2:ℝ)^d * radius d)
    linarith [mul_le_mul_of_nonneg_left right (by positivity : 0 ≤ (2:ℝ)^d)]
  refine ⟨?_,lower,by linarith,?_⟩
  · have bound : c * base d ^ 2000 ≤ base d ^ 2001 * b := by
      calc
        _ ≤ c * radius d := by gcongr
        _ ≤ (d:ℝ) * (τ*b) := left
        _ ≤ (base d)^3000 * (1/(base d)^999*b) := by gcongr; exact (base_pow hd).le
        _ = _ := by field_simp
    rw [div_le_iff₀ (by positivity)]
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (base d)^2000)
    linarith [mul_le_mul_of_nonneg_left bound hp.le,
      mul_le_mul_of_nonneg_left x (pow_nonneg hp.le 2000),pow_nonneg hp.le 2000]
  · have pos : 0 ≤ scale d := by unfold scale; positivity
    have y : (2:ℝ)^d * star K d ≤ (K+1)*scale d := by
      change _ ≤ (K+1)*((2:ℝ)^d*radius d)
      linarith [mul_le_mul_of_nonneg_left lim (by positivity : 0 ≤ (2:ℝ)^d)]
    linarith [mul_nonneg hc.le pos,show 0 ≤ μ by linarith [show 0 ≤ (2:ℝ)^d by positivity]]

end Response.Cube
