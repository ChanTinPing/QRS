module

public import TerminalDegreeLateEnergyMinFuel
public import BookPrivateCavitySameMStaticTrueDegreeGateCanonicalPredictorTail
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM
open Filter Topology
open scoped Topology
noncomputable section

theorem late_degree_joint_abs_limit (M₁ M₂ J Q₁ Q₂ R : ℝ) (e : ℕ→ℝ)
    (ht : Tendsto e atTop (𝓝 0))
    (h : ∀ m : ℕ,∃ k≥m,∃ x y : ℝ,
      |x-Q₁|≤e k ∧ |y-Q₂|≤e k ∧ |M₁-x|≤R ∧ |M₂-y|≤R ∧ |J-x*y|≤R) :
    |M₁-Q₁|≤R ∧ |M₂-Q₂|≤R ∧ |J-Q₁*Q₂|≤R := by
  choose k hk x y hx hy h1 h2 hJ using h
  have hK : Tendsto k atTop atTop := by
    refine tendsto_atTop.2 ?_
    intro m
    exact (eventually_ge_atTop m).mono (fun a hm => hm.trans (hk a))
  have hX : Tendsto x atTop (𝓝 Q₁) := by
    refine tendsto_iff_dist_tendsto_zero.mpr ?_
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (ht.comp hK)
      (Eventually.of_forall fun _=>dist_nonneg) ?_
    exact Eventually.of_forall (fun a => by
      rw [Real.dist_eq]
      exact hx a)
  have hY : Tendsto y atTop (𝓝 Q₂) := by
    refine tendsto_iff_dist_tendsto_zero.mpr ?_
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (ht.comp hK)
      (Eventually.of_forall fun _=>dist_nonneg) ?_
    exact Eventually.of_forall (fun a => by
      rw [Real.dist_eq]
      exact hy a)
  exact ⟨le_of_tendsto (tendsto_const_nhds.sub hX).abs (Eventually.of_forall h1),
    le_of_tendsto (tendsto_const_nhds.sub hY).abs (Eventually.of_forall h2),
    le_of_tendsto (tendsto_const_nhds.sub (hX.mul hY)).abs (Eventually.of_forall hJ)⟩

end
end JSP960.BookPrivateCavity.SameM
