module

public import ERGridCal
@[expose] public section

/-! Each positive cell is represented by a point within mesh distance
of its support. Weak approximation follows by uniform continuity. -/
noncomputable section
namespace Response.ERLower.Chart
open MeasureTheory Finset Filter Response.ER QRSColour Response.ER.Probe
open scoped Classical Topology

variable {k n : ℕ} {d : ℝ} (hk : 2 ≤ k)

namespace Cover

variable {δ : ℝ} (C : Cover UnitInterval δ) (E : Cover (Hard k) δ)
  (μ : ProbabilityMeasure (T k)) {P : ER.Law}


theorem point_close (hd : 0 ≤ δ) (i : C.I) (j : E.I) (hm : (C.cell E i j).mass μ ≠ 0)
    (t : T k) (ht : (C.cell E i j).w t ≠ 0) :
    dist t ((C.row i).base μ,(C.cell E i j).hard μ) ≤ δ := by
  change C.w i t.1 * E.w j t.2 ≠ 0 at ht
  have h := mul_ne_zero_iff.mp ht
  rw [dist_comm]
  change max (dist ((C.row i).base μ) t.1) (dist ((C.cell E i j).hard μ) t.2) ≤ δ
  apply max_le
  · have hn : (C.row i).mass μ ≠ 0 := fun hz => hm (C.zero_cell E μ i hz j)
    rw [Subtype.dist_eq, Real.dist_eq,Mask.base,dite_eq_right hn]
    apply (C.row i).close μ (f:=fun x => x.1.val) (by fun_prop) hn
    intro x hx
    simpa only [Subtype.dist_eq,Real.dist_eq] using C.close i x.1 t.1 hx h.1
  rw [Subtype.dist_eq]
  apply (dist_pi_le_iff hd).mpr
  intro a
  rw [Real.dist_eq]
  apply (C.cell E i j).close μ (Mask.hard_cont a) hm
  intro x hx
  change C.w i x.1 * E.w j x.2 ≠ 0 at hx
  have hc := E.close j x.2 t.2 (mul_ne_zero_iff.mp hx).2 h.2
  rw [Subtype.dist_eq] at hc
  simpa only [Real.dist_eq] using (dist_pi_le_iff hd).mp hc a

theorem grid_error (h : Balanced P μ) (hd : 0 ≤ δ) (f : C(T k,ℝ)) {ε : ℝ}
    (he : ∀ t u, dist t u ≤ δ → |f t - f u| ≤ ε) :
    |(∫ t, f t ∂(C.grid E μ h).law.toMeasure) - (∫ t, f t ∂μ.toMeasure)| ≤ ε := by
  rw [abs_sub_comm,C.grid_read E μ h,← C.rows μ f.continuous,← sum_sub_distrib]
  have tot : ∑ i, ∑ j, (C.cell E i j).mass μ * ε = ε := by
    simp only [← sum_mul,C.row_mass E μ,C.total_mass μ,one_mul]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ tot.le)
  apply sum_le_sum
  intro i _
  rw [← C.cells E μ i f.continuous,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro j _
  by_cases hz : (C.cell E i j).mass μ = 0
  · rw [← (C.cell E i j).cancel μ f.continuous,hz]
    simp
  exact (C.cell E i j).error μ f.continuous fun t ht => he t _ (C.point_close E μ hd i j hz t ht)

end Cover

theorem approximate {μ : ProbabilityMeasure (T k)} {P : ER.Law} (h : Balanced P μ) :
    ∃ G : ℕ → Grid k, (∀ i, avg (G i).u (fun j => ((G i).base j).val) = wild P) ∧
      Tendsto (fun i => (G i).law) atTop (𝓝 μ) := by
  let δ (i : ℕ) := (1:ℝ) / (i + 1)
  have hd (i) : 0 < δ i := by unfold δ; positivity
  let C i := Classical.choice (cover_exists (UnitInterval) (hd i))
  let E i := Classical.choice (cover_exists (Hard k) (hd i))
  refine ⟨fun i => (C i).grid (E i) μ h,fun i => (C i).grid_wild (E i) μ h,?_⟩
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨r,hr,hf⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous f.continuous) (ε/2) (half_pos he)
  have lim : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [lim.eventually (gt_mem_nhds hr)] with i hi
  rw [Real.dist_eq]
  refine lt_of_le_of_lt ((C i).grid_error (E i) μ h (hd i).le f.toContinuousMap ?_) (half_lt_self he)
  intro t u hu
  have htu := (hf (hu.trans_lt hi)).le
  rw [Real.dist_eq] at htu
  exact htu

#print axioms approximate
end Response.ERLower.Chart
