module

public import TrueFourCycleEffectiveSignedResourceProxyPathActualRankPrivateTerminalWhp
public import TrueFourCyclePrefixSignedGradientRank
public import BookPrivateCavitySameMStaticTrueDegreeGateCanonicalPredictorTail
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Filter Finset MeasureTheory
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookPrivateCavity.SameM.DegreeEnergy
open scoped Classical BigOperators Topology
noncomputable section

/-- The signed-gradient field in the earlier strict estimate is exactly
the same limiting private adjacencies, not a numerically close second
predictor. This uses uniqueness of the native limit, not uniqueness of
the effective proxy ODE's chosen solution. -/
theorem effective_proxy_canonical_private_is_native_gradient_field
    {n : ℕ} (g : Graph) (base : Offer) :
    let T := liveProposals (physicalCompleteOffers n) g
    let hw : ∀ q∈T,Eligible g q := fun _ hq=>(mem_filter.mp hq).2
    let Γ := physicalCatalog g T hw
    ∀ _τ : CutFace T,∀ K : C(ClockWindow,(CutEdge g×CutFace T)→ℝ),
      Tendsto Γ.depthMap atTop (𝓝 K) →
      ∀ u v : Fin n,nativePrefixGradientField n g base u v =
        if hu : u≠v ∧ canonicalEdge u.val v.val∈g then
          Γ.survive (extendMap K) ⟨canonicalEdge u.val v.val,List.mem_toFinset.mpr hu.2⟩ 1
        else 0 := by
  classical
  intro T hw Γ τ K hK u v
  have HE : canonicalEdge (canonicalEdge u.val v.val).1 (canonicalEdge u.val v.val).2 =
      canonicalEdge u.val v.val := by
    unfold canonicalEdge
    have hb : min u.val v.val ≤ max u.val v.val :=
      (min_le_left _ _).trans (le_max_left _ _)
    rw [min_eq_left hb,max_eq_right hb]
  by_cases hUV : u=v
  · simp [nativePrefixGradientField,hUV]
  · rw [nativePrefixGradientField,ite_eq_right hUV]
    by_cases hh : canonicalEdge u.val v.val∈g
    · rw [dite_eq_left ⟨hUV,hh⟩]
      have hH : canonicalEdge (canonicalEdge u.val v.val).1 (canonicalEdge u.val v.val).2∈g := by
        rw [HE]
        exact hh
      unfold degreeGatePhysicalRootPay
      rw [ite_eq_left hH]
      refine (degree_gate_cover_limit_is_paired_root
        (canonicalEdge u.val v.val).1 (canonicalEdge u.val v.val).2 base g T hw hH τ K hK).trans ?_
      exact congrArg (fun e : CutEdge g=>Γ.survive (extendMap K) e 1) (Subtype.ext HE)
    · rw [dite_eq_right (fun H=>hh H.2)]
      unfold degreeGatePhysicalRootPay
      rw [ite_eq_right (fun H=>hh (HE ▸ H))]

#print axioms effective_proxy_canonical_private_is_native_gradient_field
end
end JSP960.TrueFourCycle
