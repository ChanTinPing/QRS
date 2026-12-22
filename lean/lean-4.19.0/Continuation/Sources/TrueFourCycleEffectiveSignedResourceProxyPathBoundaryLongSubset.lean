module

public import TrueFourCycleEffectiveSignedResourceProxyPathBoundaryNormalizedCentre
public import TrueFourCycleEffectiveSignedResourceProxyPathDuplicatePositiveKernel
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix Finset Set Filter MeasureTheory
open scoped BigOperators Topology Classical
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Every retained positive long boundary word may be bounded by the
full one-arm tail, while no short repeated physical labels are added
in the all-short sector. -/
theorem effective_proxy_boundary_long_subset_pointwise
    (W : ℝ→Matrix I I ℝ) (hW : Continuous W) (hW0 : ∀ t i j,0≤W t i j)
    (C : Matrix I I ℝ) (hC : ∀ i j,0≤C i j)
    (s : Finset ℕ) (K : ℕ) (u v : I)
    (hLong : ∀ k∈s,K+1≤k) {a U c : ℝ} (ha : a≤U) (hc : 0≤c) :
    let F := fun z=> -(effectiveMatrixCLM (I:=I) (W z))
    (∀ t,‖F t‖≤c) →
    let f := fun p=> (effectiveOperatorMatrix (orderedLinkDyson false a F (fun _=>1) p U)*C) u v
    0≤(∑ p∈s,f p) ∧
    (∑ p∈s,f p)≤((effectiveArmTotal F false a U-effectiveArmHead F false (K+1) a U)*C) u v := by
  intro F hFcap f
  have hF : Continuous F := (effective_matrix_clm_continuous.comp hW).neg
  have hf (p : ℕ) : 0≤f p := by
    unfold f
    rw [Matrix.mul_apply]
    exact sum_nonneg fun j _=>mul_nonneg
      (effective_proxy_unsigned_dyson_entry_nonneg W hW hW0 p ha u j) (hC j v)
  refine ⟨sum_nonneg fun p _=>hf p,?_⟩
  have hLimit := effective_signed_arm_matrix_partial_sums false a U F hF hc hFcap
  have hEntry : Continuous (fun A : Matrix I I ℝ => A u v) :=
    (continuous_apply v).comp (continuous_apply u)
  have h' := hEntry.continuousAt.tendsto.comp
    (hLimit.mul (show Tendsto (fun _ : ℕ=>C) atTop (𝓝 C) from tendsto_const_nhds))
  have hlim :
      Tendsto (fun n : ℕ=>∑ p∈range n,f p) atTop (𝓝 ((effectiveArmTotal F false a U*C) u v)) := by
    simpa [f,effectiveArmTotal,Function.comp_def,Matrix.sum_apply,Finset.sum_mul] using h'
  let h := range (K+1)
  have hd : Disjoint s h := by
    rw [Finset.disjoint_left]
    intro k hk he
    exact (Nat.not_lt_of_ge (hLong k hk)) (mem_range.mp he)
  have hAll : (∑ p∈s∪h,f p)≤(effectiveArmTotal F false a U*C) u v := by
    apply ge_of_tendsto hlim
    filter_upwards [eventually_ge_atTop ((s∪h).sup id+1)] with n hn
    apply sum_le_sum_of_subset_of_nonneg _ (fun p _ _=>hf p)
    intro p hp
    have hP : p≤(s∪h).sup id := Finset.le_sup (f := id) hp
    exact mem_range.mpr (by omega)
  rw [sum_union hd] at hAll
  have hHead : (∑ p∈h,f p)=(effectiveArmHead F false (K+1) a U*C) u v := by
    unfold h f effectiveArmHead
    simp only [effective_ordered_evolution_at_start,effective_operator_matrix_sum,Finset.sum_mul,
      Matrix.sum_apply]
  rw [hHead] at hAll
  rw [sub_mul,Matrix.sub_apply]
  exact (le_sub_iff_add_le).2 hAll

#print axioms effective_proxy_boundary_long_subset_pointwise
end
end JSP960.TrueFourCycle
