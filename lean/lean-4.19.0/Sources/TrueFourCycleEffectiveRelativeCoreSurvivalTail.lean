module

public import TrueFourCycleEffectiveRelativeCoreDepthTail
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset Set Filter JSP960.BookPrivateCavity
open scoped Classical BigOperators Topology
noncomputable section
variable {E T : Type*} [DecidableEq T] [Fintype E] [Fintype T]

set_option maxHeartbeats 1000000 in
theorem effective_core_finite_survival_tail (C : Catalog (E:=E) (T:=T))
    (K : C(ClockWindow,(E×T)→ℝ)) (hK : Tendsto C.depthMap atTop (𝓝 K))
    {B : ℝ} (hB : 0≤B) (hRow : ∀ e,((C.offers e).card:ℝ)≤B)
    (d : ℕ) (hd : 4*B≤(d:ℝ)+2) (e : E) (t : ClockWindow) :
    |C.survive (C.depthHit d) e t-C.survive (extendMap K) e t|≤
      B*(2*((2*B)^d/(Nat.factorial (d+1):ℝ))) := by
  have hN := effective_core_depth_factorial_tail C K hK hB hRow d hd
  have H (a : T) : |C.depthHit d e a t-extendMap K e a t|≤2*((2*B)^d/(Nat.factorial (d+1):ℝ)) := by
    have h := pointwise_dist_le (C.depthMap d) K t e a
    have hClip : clipTime t=t := clipTime_of_mem t.property
    simpa only [extendMap,hClip,Catalog.depthMap,ContinuousMap.coe_mk] using h.trans hN
  unfold Catalog.survive
  refine (abs_prod_sub_prod_le (C.offers e) _ _ ?_ ?_).trans ?_
  · intro a _
    obtain ⟨h₀,h₁⟩ := depthHit_bounds C d e a t t.property
    exact ⟨sub_nonneg.mpr (h₁.trans t.property.2),sub_le_self _ h₀⟩
  · intro a _
    obtain ⟨h₀,h₁⟩ := limitHit_bounds C K hK t e a
    exact ⟨sub_nonneg.mpr (h₁.trans t.property.2),sub_le_self _ h₀⟩
  · simp only [sub_sub_sub_cancel_left]
    refine (Finset.sum_le_sum (s:=C.offers e) (g:=fun _=>2*((2*B)^d/(Nat.factorial (d+1):ℝ)))
      (fun a _=>by rw [abs_sub_comm]; exact H a)).trans ?_
    rw [Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (hRow e) (by positivity)

#print axioms effective_core_finite_survival_tail
end
end JSP960.TrueFourCycle
