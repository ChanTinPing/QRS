module

public import ERHistoryIID
@[expose] public section

/-! Plugging the history means into any fixed finite-degree continuous
test has vanishing mean absolute error. In particular this holds for
all cells of the conditioned colour word, before forgetting histories. -/
noncomputable section
namespace Response.ERLower.WordKernel
open MeasureTheory Real Filter Finset Response.ER Response.ER.Profile Response.ER.Probe
open scoped Classical Topology

variable {l n : ℕ}

def err (H : History l) (f : Inputs n → ℝ) :=
  raw H.ν H.U (fun h u => |f u - f (lookup H h)|)

theorem affine_modulus {f : Inputs n → ℝ} (cf : Continuous f) {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u v, |f u - f v| ≤ ε + C * dist u v := by
  let g := BoundedContinuousFunction.mkOfCompact (ContinuousMap.mk _ cf)
  have bd (u) : |f u| ≤ ‖g‖ := by simpa [Real.norm_eq_abs,g] using g.norm_coe_le_norm u
  obtain ⟨δ,p,small⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous cf) ε he
  refine ⟨2*‖g‖/δ,by positivity,fun u v => ?_⟩
  rcases lt_or_ge (dist u v) δ with lo|hi
  · have h := small lo
    rw [Real.dist_eq] at h
    exact h.le.trans (le_add_of_nonneg_right (by positivity))
  have a := mul_le_mul_of_nonneg_left hi (show 0 ≤ 2*‖g‖/δ by positivity)
  rw [div_mul_cancel₀ _ p.ne'] at a
  exact (abs_sub _ _).trans (by linarith only [he,a,bd u,bd v])

theorem err_bound {f : Inputs n → ℝ} (cf : Continuous f) {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, ∀ {l : ℕ} (H : History l), err H f ≤ ε + C * ((n:ℝ) * spread H) := by
  obtain ⟨C,nn,h⟩ := affine_modulus cf he
  refine ⟨C,fun {l} H => ?_⟩
  let F (i : Fin n → H.J) (u : Inputs n) := ε + C * travel H i u
  refine le_trans (b:=raw H.ν H.U F) ?_ ?_
  · exact raw_mono _ _ (fun _ => (cf.sub continuous_const).abs)
      (fun i => continuous_const.add (continuous_const.mul (travel_cont H i)))
      (fun i u => (h u _).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (travel_dist H i u) nn)))
  rw [← travel_avg]
  have eq (i : Fin n → H.J) :
      (∫ u, F i u ∂ER.joint (H.U ∘ i)) =
        ε + C * ∫ u, travel H i u ∂ER.joint (H.U ∘ i) := by
    have int := (travel_cont H i).integrable_of_hasCompactSupport
      (μ:=ER.joint (H.U ∘ i)) (HasCompactSupport.of_compactSpace _)
    unfold F
    rw [integral_add (integrable_const ε) (int.const_mul C),integral_const_mul]
    simp
  simp only [raw,eq,Probe.add,Probe.scale,avg_const,le_refl]

variable {k : ℕ} {d : ℝ} (hd : 0 < d) (hk : 2 ≤ k)
    (size : 100000000000001 ≤ k) (hl : 129 ≤ log k)
    (hw : d ∈ Set.Icc (ER.left k) (ER.right k))
    (D : ℕ → ℕ) (grows : Tendsto D atTop atTop)

include size hl hw grows in
theorem err_limit {f : Inputs n → ℝ} (cf : Continuous f) :
    Tendsto (fun l => err (chosen hd hk D l) f) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall fun _ => ha.trans_le (raw_nonneg _ _ fun _ _ => abs_nonneg _)
  intro ε he
  obtain ⟨C,bound⟩ := err_bound cf (half_pos he)
  have lim := ((spread_limit hd hk size hl hw D grows).const_mul (n:ℝ)).const_mul C
  filter_upwards [lim.eventually (gt_mem_nhds (show C*((n:ℝ)*0) < ε/2 by linarith))]
    with l small
  exact (bound _).trans_lt (by linarith)

def wordErr (hk : 2 ≤ k) (n : ℕ) (H : History l) :=
  ∑ w : Word k n, err H (fun u => (conditional hk u).w w)

include size hl hw grows in
theorem wordErr_limit (n : ℕ) :
    Tendsto (fun l => wordErr hk n (chosen hd hk D l)) atTop (𝓝 0) := by
  simpa only [wordErr,sum_const_zero] using tendsto_finsetSum univ
    (fun w _ => err_limit hd hk size hl hw D grows (word_cont hk (w : Word k n)))

#print axioms wordErr_limit
end Response.ERLower.WordKernel
