module

public import ERStageLimit
@[expose] public section

/-! Any polynomially sublinear reserve of at most n^a pairs with
1/2 ≤ a < 1 is compatible with the factorial block cutoff. -/
noncomputable section
namespace Response.ERLower.Macro
open Filter Real Finset Response.ER Response.ER.Profile Response.ER.Probe Response.SATGraph
open scoped Classical Topology

variable {d : ℝ} (hd : 0 < d) {K H : ℕ → ℕ}

private theorem log_small {a : ℝ} (ha : a < 1) (c : ℝ) :
    Tendsto (fun i => 8*(c+2*log (host i:ℝ)) / (host i:ℝ)^(1-a)) atTop (𝓝 0) := by
  have large : Tendsto (fun i => (host i:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (show Tendsto host atTop atTop from
      tendsto_atTop.2 fun j => (eventually_ge_atTop j).mono (fun i h => by unfold host; omega))
  have p := sub_pos.mpr ha
  have l := (isLittleO_log_rpow_atTop p).tendsto_div_nhds_zero.comp large
  have v := tendsto_inv_atTop_zero.comp ((tendsto_rpow_atTop p).comp large)
  have h := ((v.const_mul c).add (l.const_mul 2)).const_mul 8
  simp only [mul_zero,add_zero] at h
  refine h.congr fun i => ?_
  simp only [Function.comp_apply,div_eq_mul_inv]
  ring

include hd in
theorem reserve_small_of_blocks {a : ℝ} (ha : 1/2 ≤ a) (lt : a < 1)
    (bound : ∀ᶠ i in atTop, (H i:ℝ) ≤ (host i:ℝ)^a)
    (sized : ∀ᶠ i in atTop, B (K i)^2 ≤ host i) :
    Small d K H := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (log_small lt (1+2*log (d+1))) ?_ ?_
  · refine Eventually.of_forall fun i => ?_
    have l : 0 ≤ log (2*(M d (K i) i)+1:ℝ) :=
      log_nonneg (le_add_of_nonneg_left (by positivity))
    unfold overhead
    positivity
  filter_upwards [bound,sized] with i hi bs
  let x := (host i:ℝ)
  let b := B (K i)
  let m := M d (K i) i
  have one : 1 ≤ x := by unfold x; exact_mod_cast NeZero.pos (host i)
  have pos : 0 < x := by linarith
  change b^2 ≤ host i at bs
  have small : (b:ℝ) ≤ x^a := by
    refine le_trans ?_ (rpow_le_rpow_of_exponent_le one ha)
    rw [← sqrt_eq_rpow]
    exact le_sqrt_of_sq_le (by unfold x; exact_mod_cast bs)
  have le : 2*(m:ℝ) ≤ d*x :=
    (div_le_iff₀ pos).mp (sub_nonneg.mp (size_bounds hd (K i) i).1)
  have lower : 0 ≤ log (2*(m:ℝ)+1) := log_nonneg (le_add_of_nonneg_left (by positivity))
  have upper : log (2*(m:ℝ)+1) ≤ log (d+1) + log x := by
    rw [← log_mul (by positivity) pos.ne']
    exact log_le_log (by positivity) (by linarith)
  change (2*H i+6*b:ℝ)*(1+2*log (2*(m:ℝ)+1))/x ≤
    8*(1+2*log (d+1)+2*log x)/x^(1-a)
  rw [rpow_sub pos, rpow_one,div_div_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ pos.le
  calc
    _ ≤ (8*x^a)*(1+2*log (d+1)+2*log x) := mul_le_mul
      (by change (H i:ℝ) ≤ x^a at hi; linarith) (by linarith) (by positivity) (by positivity)
    _ = _ := by ring

include hd in
theorem reserve_small {a : ℝ} (ha : 1/2 ≤ a) (lt : a < 1)
    (bound : ∀ᶠ i in atTop, (H i:ℝ) ≤ (host i:ℝ)^a) :
    Small d (cutoff B) H :=
  reserve_small_of_blocks hd ha lt bound (Eventually.of_forall fun i =>
    Nat.findGreatest_spec (P:=fun j => B j ^ 2 ≤ host i) (Nat.zero_le i) (by simp [B,host]))

#print axioms reserve_small
end Response.ERLower.Macro
