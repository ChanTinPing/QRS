module

public import ERHistoryAverage
@[expose] public section

/-! A uniform one-step estimate on conditional dispersion, independent
of both the cutoff and the depth of the bare trees. -/
noncomputable section
namespace Response.ERLower.WordKernel
open MeasureTheory Real Filter Finset Response.ER Response.ER.Profile Response.ER.Probe Macro
open scoped Classical Topology

variable {k l : ℕ} {d : ℝ} (hd : 0 < d) (hk : 2 ≤ k)

theorem one_absence {P : ER.Law} (win : SoftWindow ((k:ℝ)-1) d)
    (small : wild P ≤ 1/((k:ℝ)-1)) :
    exp (d * (missOne k P - 1)) ≤ 2 / ((k:ℝ)-1)^2 := by
  let m := (k:ℝ)-1
  have hm : 0 < m := by unfold m; linarith [win.size]
  have h := window_absence_main win small
  have e : -2*d*(1-wild P)/(((k:ℝ)-1)+1) =
      d*(missOne k P-1) + d*(missOne k P-1) := by
    rw [sub_add_cancel]
    unfold missOne
    ring
  rw [e,exp_add,← sq] at h
  have s : 2 / m^4 ≤ (2/m^2)^2 := by
    field_simp
    norm_num
  exact le_of_sq_le_sq (h.trans s) (by positivity)

theorem spread_half {P : ER.Law} (H : History l) (mix : Mixture H.ν H.U P)
    (win : SoftWindow ((k:ℝ)-1) d) (small : wild P ≤ 1/((k:ℝ)-1))
    (cut : 1/2 ≤ normalizer d l) :
    spread (deeper hk hd H) ≤ 1/2 * spread H := by
  have big : 3 ≤ k := by exact_mod_cast (show (3:ℝ) ≤ k by linarith [win.size])
  have hm : 0 < (k:ℝ)-1 := by linarith [win.size]
  have pos : 0 < (k:ℝ) := by linarith
  have ns := (spread_range H).1
  have nr : 0 ≤ missOne k P := (base_pos hk).le.trans
    (sub_le_sub_left (div_le_div_of_nonneg_right
      (sub_le_self _ (scalar_bounds P).1) pos.le) _)
  let a := variationFactor k 1 (spread H)
  have nn : 0 ≤ a := by unfold a variationFactor; positivity
  have ha : a ≤ 6 * spread H := by
    unfold a variationFactor
    apply mul_le_mul_of_nonneg_right _ ns
    field_simp
    linarith
  have bill := shifted_pay hd cut (fun j => missOne k P ^ j)
    (fun j => pow_nonneg nr j) (poisson_pgf d (missOne k P))
  have fee := bill.trans (mul_le_mul_of_nonneg_left (one_absence win small) (by positivity))
  have cheap : 2*d*(2/((k:ℝ)-1)^2) ≤ 0.000004 := by
    rw [show 2*d*(2/((k:ℝ)-1)^2) = 4 * (d / ((k:ℝ)-1)^2) by ring]
    linarith only [(window_small_d win).2]
  rw [spread_next]
  refine le_trans (b:=avg (tag hd l)
    (fun j => (2*a) * ((j.val:ℝ) * missOne k P^(j.val-1)))) ?_ ?_
  · apply Probe.mono
    intro j
    refine (local_bound big H mix j).trans_eq ?_
    unfold a
    ring
  rw [Probe.scale]
  refine (mul_le_mul_of_nonneg_left (fee.trans cheap) (show 0 ≤ 2*a by positivity)).trans ?_
  linarith only [ha,ns]

theorem spread_tree {P : ER.Law} (fixed : Fixed hk hd P l)
    (win : SoftWindow ((k:ℝ)-1) d) (small : wild P ≤ 1/((k:ℝ)-1))
    (cut : 1/2 ≤ normalizer d l) (n : ℕ) :
    spread (tree hk hd P l n) ≤ (1/2:ℝ)^n := by
  induction n with
  | zero => rw [pow_zero]; exact (spread_range _).2
  | succ n ih =>
    rw [tree,pow_succ']
    exact (spread_half hd hk _ (tree_exact hk hd fixed n).1 win small cut).trans
      (mul_le_mul_of_nonneg_left ih (by norm_num))

theorem spread_limit (size : 100000000000001 ≤ k) (hl : 129 ≤ log k)
    (hw : d ∈ Set.Icc (ER.left k) (ER.right k))
    (D : ℕ → ℕ) (grows : Tendsto D atTop atTop) :
    Tendsto (fun l => spread (chosen hd hk D l)) atTop (𝓝 0) := by
  have geom := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).comp grows
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds geom
    (Eventually.of_forall fun _ => (spread_range _).1) ?_
  filter_upwards [scalar_fixed hd hk size hl hw,
    (normalizer_tendsto hd).eventually (lt_mem_nhds (show (1:ℝ)/2 < 1 by norm_num))]
    with l fixed cut
  exact spread_tree hd hk fixed.1 (soft_window size hl hw) fixed.2 cut.le (D l)

#print axioms spread_limit
end Response.ERLower.WordKernel
