module

public import Response.Cube.Scale
@[expose] public section

noncomputable section
open Filter Finset
namespace Response.Cube

/-- Only coarse tree estimates are needed. The root relative error and
overflow tolerances are fixed by the common auxiliary scale. -/
def TreeScale (d : ℕ) (c C τ b : ℝ) :=
  τ ≤ 1/(base d)^999 ∧ 0 ≤ b ∧ b ≤ 1 ∧
  c*radius d ≤ d*(τ*b) ∧ (d:ℝ)*(τ*b) ≤ C*radius d

/-- Reduction to individual query constructions. The numeric constants,
ceilings, collision errors, stopping and final limits are discharged here.
The inputs still require the tree probability law and concrete records. -/
theorem from_logged_trees {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (τ b : ℕ → ℝ) (ht : ∀ d, 0 < τ d) (hu : ∀ d, τ d ≤ 1)
    (tree : ∀ᶠ d in atTop, TreeScale d c C (τ d) (b d))
    (early : ∀ᶠ d in atTop, PrefixPaths (clockSampling d (τ d) (ht d).le (hu d))
      (τ d) (b d) (1/(base d)^6) (work (base d)))
    (pairs : ∀ K : ℝ, 1 ≤ K → ∀ᶠ d in atTop, ∀ x, ∀ I ∈ candidates d (star K d),
      StarPaths (clockSampling d (τ d) (ht d).le (hu d)) x I
        (τ d) (b d) (1/(base d)^6) (work (base d)) (threshold (base d))) :
    JohnsonPinto := by
  let K := max 1 (128/c^2)
  have k : 1 ≤ K := le_max_left _ _
  have k' : 128 ≤ K*c^2 := (div_le_iff₀ (by positivity)).mp (le_max_right _ _)
  have bounds := radius_bounds K k
  have x32 := base_tends.eventually (eventually_ge_atTop 32)
  have xc := base_tends.eventually (eventually_ge_atTop (2/c))
  have hd : ∀ᶠ d : ℕ in atTop, 0 < (d:ℝ) := tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop 0)
  have hl : ∀ᶠ d : ℕ in atTop, 0 < Real.log d :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_gt_atTop 0)
  have match' : ∀ᶠ d in atTop,
      let μ := edges d * (τ d * b d)
      1/(base d)^2 ≤ b d ∧ (2:ℝ)^d ≤ μ ∧ (c/4)*scale d ≤ μ/2 ∧
        2*μ + (2:ℝ)^d * star K d + μ ≤ (2*C+K+c+2)*scale d := by
    filter_upwards [x32,xc,hd,tree,bounds] with d hx hx' h0 tr r
    exact match_scale hc hx hx' h0 (ht d) tr.1 tr.2.1 r.1 r.2.2.1 tr.2.2.2.1 tr.2.2.2.2
  have entropy : ∀ᶠ d in atTop,
      ((star K d:ℝ)+2)*Real.log d ≤ trials (star K d)*((τ d*b d)^2/2) ∧
      ((star K d:ℝ)+2)*Real.log d ≤ (2*Real.log 2-1)*trials (star K d)*τ d^2 := by
    filter_upwards [x32,hd,hl,tree,bounds] with d hx h0 hl' tr r
    have h : 1 ≤ base d := by linarith
    have e : base d ≤ base d ^ 2000 := by
      simpa using pow_le_pow_right₀ h (show (1:ℕ) ≤ 2000 by decide)
    exact enough_trials h0 hl' hc k' tr.2.2.2.1
      (by linarith [r.1,r.2.1]) (ht d) tr.2.1 tr.2.2.1
  apply from_scans (c:=c/4) (C:=2*C+K+c+2) (by positivity) (by linarith)
    (star K) (fun d => trials (star K d)) (fun d => cutoff (star K d) (τ d))
    (fun d => work (base d)) (fun d => threshold (base d)) τ b
    (fun d => 1/base d) (fun d => 1/(base d)^6)
    ht hu _ _ _ _ _ _ early _ (pairs K k) _ _ _ _
  · filter_upwards [x32,tree] with d hx tr
    have p : 0 < base d := by linarith
    exact ⟨tr.2.1,tr.2.2.1,by positivity,by rw [div_le_div_iff₀ p (by norm_num)]; linarith⟩
  · filter_upwards [x32,tree] with d hx tr
    exact power_small hx (ceil_powers hx).2.1 (ht d) tr.1
  · filter_upwards with d
    exact Nat.le_ceil _
  · filter_upwards [match'] with d h
    exact h.2.1
  · filter_upwards [match'] with d h
    exact h.2.2.1
  · filter_upwards [match'] with d h
    exact h.2.2.2
  · filter_upwards [x32,bounds,tree] with d hx r tr
    exact selection_cap hx (r.1.trans r.2.1) r.2.2.2 (ht d) tr.1
  · filter_upwards [x32,hd,bounds,tree,match'] with d hx h0 r tr m
    exact power_budget hx (base_pow h0) r.2.2.2 (ceil_powers hx).1 (ceil_powers hx).2.1
      (ht d) tr.1 m.1 le_rfl
  · exact tendsto_const_nhds.div_atTop base_tends
  · filter_upwards [entropy] with d h
    exact h.1
  · filter_upwards [entropy] with d h
    exact h.2

end Response.Cube
