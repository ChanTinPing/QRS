module

public import TrueFourCycleEffectiveSignedResourceProxyLocalFTC
@[expose] public section

namespace JSP960.TrueFourCycle
noncomputable section

theorem effective_proxy_uncurry_norm {E T : Type*} [Fintype E] [Fintype T] (f : E→T→ℝ) :
    ‖fun q : E×T=>f q.1 q.2‖=‖f‖ := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro q
    exact (norm_le_pi_norm (f q.1) q.2).trans (norm_le_pi_norm f q.1)
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro e
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro q
    exact norm_le_pi_norm (fun i : E×T=>f i.1 i.2) (e,q)

theorem effective_proxy_uncurry_continuous {E T : Type*} (f : ℝ→E→T→ℝ) (hf : Continuous f) :
    Continuous (fun t (q : E×T)=>f t q.1 q.2) := by
  apply continuous_pi
  intro q
  exact continuous_pi_iff.mp (continuous_pi_iff.mp hf q.1) q.2

#print axioms effective_proxy_uncurry_norm
end
end JSP960.TrueFourCycle
