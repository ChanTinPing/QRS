module

public import ERChartGrid
@[expose] public section

/-! Continuous finite partitions with small supports. -/
noncomputable section
namespace Response.ERLower.Chart
open MeasureTheory Finset Filter Response.ER QRSColour Response.ER.Probe
open scoped Classical Topology

variable {k n : ℕ} {d : ℝ} (hk : 2 ≤ k)

structure Cover (X : Type) [MetricSpace X] (δ : ℝ) where
  I : Type
  finite : Fintype I
  w : I → C(X,ℝ)
  nn : ∀ i x, 0 ≤ w i x
  total : ∀ x, @Finset.sum I ℝ _ (@univ I finite) (fun i => w i x) = 1
  close : ∀ i x y, w i x ≠ 0 → w i y ≠ 0 → dist x y ≤ δ

attribute [instance] Cover.finite

theorem cover_exists (X : Type) [MetricSpace X] [CompactSpace X] {δ : ℝ}
    (hδ : 0 < δ) : Nonempty (Cover X δ) := by
  obtain ⟨t,_,ht,hcov⟩ := finite_cover_balls_of_compact
    (isCompact_univ : IsCompact (Set.univ : Set X)) (half_pos hδ)
  let := ht.fintype
  let f (i : t) (x : X) := max 0 (δ/2 - dist x i.val)
  have fc (i : t) : Continuous (f i) := by unfold f; fun_prop
  have fn (i : t) (x : X) : 0 ≤ f i x := le_max_left _ _
  have sp (x : X) : 0 < ∑ i, f i x := by
    obtain ⟨i,hi,h⟩ := Set.mem_iUnion₂.mp (hcov (Set.mem_univ x))
    exact (lt_max_of_lt_right (sub_pos.mpr (Metric.mem_ball.mp h))).trans_le
      (single_le_sum (f:=fun i => f i x) (fun j _ => fn j x) (mem_univ (⟨i,hi⟩ : t)))
  refine ⟨⟨t,ht.fintype,fun i => ⟨fun x => f i x / ∑ j, f j x,
    (fc i).div (continuous_finsetSum _ fun j _ => fc j) (fun x => (sp x).ne')⟩,
    fun i x => div_nonneg (fn i x) (sp x).le,?_,?_⟩⟩
  · intro x
    exact (sum_div _ _ _).symm.trans (div_self (sp x).ne')
  intro i x y hx hy
  have lt (z : X) (hz : f i z / ∑ j, f j z ≠ 0) : dist z i.val < δ/2 := by
    by_contra! h
    exact hz (by rw [show f i z = 0 from max_eq_left (sub_nonpos.mpr h),zero_div])
  exact (dist_triangle_right x y i.val).trans (by linarith [lt x hx,lt y hy])

#print axioms cover_exists
end Response.ERLower.Chart
