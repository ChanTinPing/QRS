module

public import TrueFourCycleEffectiveSignedResourceProxyPathOccupiedFiniteSum
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookSingleSurvival.AllPairPool
open scoped Classical BigOperators
noncomputable section

set_option maxHeartbeats 6000000 in
/-- Once the actual opposite root has been fixed, every nonzero core
in the native signed sum has the very same physical star anchor.
Thus the native sum over all possible anchors collapses *before*
taking its absolute value. -/
theorem effective_proxy_occupied_roster_anchor_collapse
    {N L : ℕ} {g : Graph}
    (hSort : ∀ e∈g.toFinset,e.1<e.2)
    (hBound : ∀ e∈g.toFinset,e.2<N)
    (u : GraphVertex g) (x y : effectivePhysicalSpoke g u) (T : Offer)
    (hNe : x.val.val≠y.val.val) (F : ℕ→(Fin (L+1)↪ℕ)→ℝ) :
    (∑ v∈range N,∑ xs∈nativeBoundedConeWords N L,
      if (OwnedMarkedCore.cone v L xs).valid T g x.val.val ∧
        coneSpoke v xs (Fin.last L)=y.val.val then F v xs else 0) =
      ∑ xs∈nativeBoundedConeWords N L,
        if (OwnedMarkedCore.cone u.val L xs).valid T g x.val.val ∧
          coneSpoke u.val xs (Fin.last L)=y.val.val then F u.val xs else 0 := by
  classical
  have hu : u.val<N := by
    have h := hBound _ x.val.property
    rcases x.property with hx|hx
    · exact hx ▸ (hSort _ x.val.property).trans h
    · exact hx ▸ h
  have hEnd (a b : ℕ) : endpointOf (edge a b) a := by
    change min a b=a ∨ max a b=a
    by_cases h : a≤b
    · exact Or.inl (min_eq_left h)
    · exact Or.inr (max_eq_left (le_of_not_ge h))
  apply sum_eq_single_of_mem u.val (mem_range.mpr hu)
  intro v _ hv
  apply sum_eq_zero
  intro xs _
  have hn : ¬ ((OwnedMarkedCore.cone v L xs).valid T g x.val.val ∧
      coneSpoke v xs (Fin.last L)=y.val.val) := by
    rintro ⟨hValid,hOpp⟩
    have hX : endpointOf x.val.val v := by
      rw [hValid.2.2.2.2.2.1]
      exact hEnd _ _
    have hY : endpointOf y.val.val v := by
      rw [←hOpp]
      exact hEnd _ _
    exact hv (effective_proxy_common_endpoint_unique
      (hSort _ x.val.property) (hSort _ y.val.property) hNe hX x.property hY y.property)
  rw [ite_eq_right hn]

#print axioms effective_proxy_occupied_roster_anchor_collapse
end
end JSP960.TrueFourCycle
