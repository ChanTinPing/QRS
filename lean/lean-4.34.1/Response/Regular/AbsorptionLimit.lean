module

public import Response.Regular.SizeLimit
@[expose] public section

open Real Filter Topology
noncomputable section
namespace Response.Regular

def minimumMass (k : ℕ) := 1/(16*(k:ℝ)^2)

def sizeCost (k n : ℕ) (p : ℝ) := (4/minimumMass k) * scaledSize k n p * ((4:ℕ):ℝ) * n

variable {ι : Type*} {f : Filter ι} {r j : ι → ℕ} {p : ι → ℝ}

theorem cost_scale (hr : Tendsto r f atTop)
    (hj : Tendsto (fun i => (j i:ℝ)/r i - 2*log (r i)) f (𝓝 0)) (h : InBand r p f)
    (n : ∀ᶠ i in f, 2 ≤ j i) :
    Tendsto (fun i => sizeCost (r i) (j i) (p i)*log (r i)) f (𝓝 9216) := by
  have t := ((size_limit hr hj h n).const_mul 256).div (degree_ratio hr hj) (by norm_num)
  norm_num at t
  refine t.congr' ?_
  filter_upwards [large_size hr,n] with i k a
  have x : 0 < (r i:ℝ) := by linarith
  have y := log_pos k
  have z : 0 < (j i:ℝ) := by exact_mod_cast (show 0 < j i by omega)
  rw [Pi.div_apply]
  unfold sizeCost minimumMass
  push_cast
  field_simp
  ring

theorem kernel_cap_limit (hr : Tendsto r f atTop) (h : InBand r p f) :
    Tendsto (fun i => (q (p i) (r i)/(1-p i)^2)^2) f (𝓝 1) := by
  simpa [Pi.div_def] using
    ((q_limit hr h).div (((band_zero hr h).const_sub 1).pow 2) (by norm_num)).pow 2

theorem absorption_limits (hr : Tendsto r f atTop)
    (hj : Tendsto (fun i => (j i:ℝ)/r i - 2*log (r i)) f (𝓝 0)) (h : InBand r p f)
    (n : ∀ᶠ i in f, 2 ≤ j i) :
    Tendsto (fun i => sizeCost (r i) (j i) (p i)/2*
      (520*(q (p i) (r i)/(1-p i)^2)^2)) f (𝓝 0) ∧
    Tendsto (fun i => sizeCost (r i) (j i) (p i)*(260*(6*log (r i)))) f (𝓝 14376960) := by
  have u := cost_scale hr hj h n
  have v : Tendsto (fun i => sizeCost (r i) (j i) (p i)) f (𝓝 0) := by
    have a := u.mul (log_grows hr).inv_tendsto_atTop
    rw [mul_zero] at a
    refine a.congr' ?_
    filter_upwards [large_size hr] with i k
    rw [Pi.inv_apply,mul_assoc,mul_inv_cancel₀ (log_pos k).ne',mul_one]
  constructor
  · simpa using (v.div_const 2).mul ((kernel_cap_limit hr h).const_mul 520)
  · have t := u.const_mul 1560
    norm_num at t
    exact t.congr' (Eventually.of_forall fun i => by ring)

theorem floor_cap (hr : Tendsto r f atTop) (h : InBand r p f) :
    ∀ᶠ i in f, exp (-(6*log (r i))) ≤ (q (p i) (r i))^2*(minimumMass (r i))^2 := by
  have g := (q_limit hr h).eventually (lt_mem_nhds (by norm_num : (1/2:ℝ)<1))
  filter_upwards [g,hr.eventually (eventually_ge_atTop 32)] with i k m
  have l : 32 ≤ (r i:ℝ) := by exact_mod_cast m
  have a : 0 < (r i:ℝ) := by linarith
  rw [exp_neg, show 6*log (r i) = ((6:ℕ):ℝ)*log (r i) by norm_num,exp_natCast_mul,exp_log a]
  have t : 16 ≤ (r i:ℝ)*q (p i) (r i) := by nlinarith
  unfold minimumMass
  field_simp
  nlinarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 16) t 2]

end Response.Regular
