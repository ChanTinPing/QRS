module

public import BookJointSurvivalEnhancedBookAssembly
@[expose] public section

/-! A deterministic positive error schedule for eventual bounds given
separately at every fixed precision. This does not interchange the
limit with the number of queried books. -/
namespace JSP960.BookJointSurvival.Timeline
open Filter
open scoped Topology
noncomputable section

theorem eventually_diagonal_positive_error (P : ℕ → ℝ → Prop)
    (hP : ∀ e > 0, ∀ᶠ n in atTop, P n e) :
    ∃ e : ℕ → ℝ, (∀ n, 0 < e n) ∧ Tendsto e atTop (𝓝 0) ∧ ∀ᶠ n in atTop, P n (e n) := by
  classical
  have hN : ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N, P n (((k:ℝ)+1)⁻¹) := by
    intro k
    exact eventually_atTop.mp (hP _ (by positivity))
  choose N hN using hN
  let S (n : ℕ) := (Finset.range (n+1)).filter (fun k => N k ≤ n)
  let A (n : ℕ) := insert 0 (S n)
  have hne (n : ℕ) : (A n).Nonempty := ⟨0, Finset.mem_insert_self _ _⟩
  let K (n : ℕ) := (A n).max' (hne n)
  have hK : Tendsto K atTop atTop := by
    apply tendsto_atTop.mpr
    intro k
    filter_upwards [eventually_ge_atTop k,eventually_ge_atTop (N k)] with n hn hnk
    apply Finset.le_max'
    exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hnk⟩)
  let e (n : ℕ) := (((K n:ℝ)+1)⁻¹)
  refine ⟨e,fun n => by unfold e; positivity,?_,?_⟩
  · have h := (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop).comp hK
    have h' : Tendsto (fun n => ((K n:ℝ)+1)) atTop atTop := by
      apply tendsto_atTop.mpr
      intro a
      filter_upwards [(tendsto_atTop.mp h) a] with n hn
      change a ≤ (K n:ℝ) at hn
      linarith
    exact tendsto_inv_atTop_zero.comp h'
  · filter_upwards [eventually_ge_atTop (N 0)] with n hn
    have hK0 : K n ∈ A n := Finset.max'_mem _ _
    have hK1 : N (K n) ≤ n := by
      rcases Finset.mem_insert.mp hK0 with hh | hh
      · simpa only [hh] using hn
      · exact (Finset.mem_filter.mp hh).2
    exact hN (K n) n hK1

end
end JSP960.BookJointSurvival.Timeline
