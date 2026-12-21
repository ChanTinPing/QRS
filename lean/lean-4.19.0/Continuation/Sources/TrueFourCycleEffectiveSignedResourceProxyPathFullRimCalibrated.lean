module

public import TrueFourCycleEffectiveSignedResourceProxyPathMissingRimPhysicalSectors
public import TrueFourCycleEffectiveSignedResourceProxyPathRepeatCentralBudget
@[expose] public section

namespace JSP960.TrueFourCycle
open Set MeasureTheory
open JSP960.TerminalInvariants JSP960.BookPrivateCavity JSP960.BookJointSurvival
open scoped Classical
noncomputable section

/-- The synthetic missing rim is only a zero-tail padding of the
unrestricted physical alphabet. Its inclusion does not use a
nonexistent resource in the private-field calibration. -/
theorem effective_proxy_full_rim_path_calibrated
    {g : Graph} (u : GraphVertex g) {L : ℕ} {D κ : ℝ} (hD : 0<D) (hκ : 1≤κ)
    (law : CutEdge g→Measure ℝ)
    (hQ : ∀ e t,t∈Icc (0:ℝ) 1 → offLifetimeTail (law e) t≤
      κ*effectiveProxySafeProfile D t)
    (x : Fin (L+1)→effectivePhysicalSpoke g u) :
    ∀ e t,t∈Icc (0:ℝ) 1→
      offLifetimeTail (effectiveLabelPathLifetimes x (fun i=>law i.val)
        (effectiveProxyFullRimLaw g u law) e) t≤κ*effectiveProxySafeProfile D t := by
  intro e t ht
  cases e with
  | inl i => exact hQ (x i).val t ht
  | inr j =>
    change offLifetimeTail (effectiveProxyFullRimLaw g u law
      (x j.castSucc) (x j.succ)) t≤_
    unfold effectiveProxyFullRimLaw
    dsimp only
    split
    · exact hQ _ t ht
    · rw [effective_proxy_absent_rim_law_zero ht.1]
      have h : 0≤effectiveProxySafeProfile D t := by
        unfold effectiveProxySafeProfile effectiveLinkPhysicalProfile
        have harg : 0 < 1 + 2 * D * max 0 t :=
          add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (by positivity) (le_max_left _ _))
        exact (div_pos zero_lt_one (Real.sqrt_pos.mpr harg)).le
      exact mul_nonneg (by linarith) h

#print axioms effective_proxy_full_rim_path_calibrated
end
end JSP960.TrueFourCycle
