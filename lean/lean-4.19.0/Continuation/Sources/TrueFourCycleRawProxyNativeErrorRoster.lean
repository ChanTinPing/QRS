module

-- Unverified source: bound the actual live-face error by the single prefix-law envelope.
public import TrueFourCycleRawProxyNativeErrorTail
public import TrueFourCycleRawProxyNativeDifference
public import TrueFourCycleRawProxyHistoryClosed
@[expose] public section

/-! Only the positive weights in a fixed accepted host are used in
the comparison. The bound charges every possible complete-host face
once, with all three deterministic output orientations per face. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookJointSurvival.Timeline
open JSP960.BookPrivateCavity MeasureTheory Set Filter intervalIntegral Finset
open scoped Topology BigOperators Interval Classical
noncomputable section

def nativeRawProxyActiveMixedError (n : ℕ) (h : PrefixTrace (lowerCommonSteps n)) (t : ℝ) : ℝ :=
  ∑ j : RawProxyFace n h,∑ i : Fin 3,nativeRawHistoryMixed n j.val i h t

def nativeRawProxyActiveEqualError (n : ℕ) (h : PrefixTrace (lowerCommonSteps n)) (t : ℝ) : ℝ :=
  ∑ j : RawProxyFace n h,∑ i : Fin 3,nativeRawHistoryEqual n j.val i h t

theorem eventually_native_raw_proxy_active_error_amount_le :
    ∀ᶠ n : ℕ in atTop,∀ (h : PrefixTrace (lowerCommonSteps n)),
      rawProxyPrimitive (nativeRawProxyActiveMixedError n h) 1+
        rawProxyPrimitive (nativeRawProxyActiveEqualError n h) 1 ≤ nativeRawProxyErrorAmount n h := by
  filter_upwards [eventually_native_raw_histories_continuous] with n hC
  intro h
  let F (T : Offer) (i : Fin 3) := nativeRawHistoryMixed n T i h
  let G (T : Offer) (i : Fin 3) := nativeRawHistoryEqual n T i h
  have hF (T : Offer) (i : Fin 3) : Continuous (F T i) := (hC T i h).1
  have hG (T : Offer) (i : Fin 3) : Continuous (G T i) := (hC T i h).2
  have hDecomp (B : Offer→Fin 3→ℝ→ℝ) (hB : ∀ T i,Continuous (B T i)) :
      (∫ t in (0:ℝ)..1,∑ j : RawProxyFace n h,∑ i : Fin 3,B j.val i t) =
        ∑ j∈rawProxyFaces n h,∑ i : Fin 3,∫ t in (0:ℝ)..1,B j i t := by
    rw [intervalIntegral.integral_finset_sum]
    · have hInner (j : RawProxyFace n h) :
          (∫ t in (0:ℝ)..1,∑ i : Fin 3,B j.val i t) =
            ∑ i : Fin 3,∫ t in (0:ℝ)..1,B j.val i t :=
        intervalIntegral.integral_finset_sum (fun i _=>(hB j.val i).intervalIntegrable 0 1)
      simp_rw [hInner]
      let U (T : Offer) := ∑ i : Fin 3, ∫ t in (0:ℝ)..1,B T i t
      change (∑ j : RawProxyFace n h,U j.val) = ∑ j∈rawProxyFaces n h,U j
      rw [←Finset.attach_eq_univ]
      exact Finset.sum_attach (s:=rawProxyFaces n h) (f:=U)
    · exact fun j _=>(continuous_finset_sum _ (fun i _=>hB j.val i)).intervalIntegrable 0 1
  have hInc : rawProxyFaces n h⊆physicalCompleteOffers n := Finset.filter_subset _ _
  have hPos (j : Offer) (i : Fin 3) :
      0≤(∫ t in (0:ℝ)..1,G j i t)+(∫ t in (0:ℝ)..1,F j i t) := by
    exact add_nonneg
      (intervalIntegral.integral_nonneg_of_forall zero_le_one (fun _=>abs_nonneg _))
      (intervalIntegral.integral_nonneg zero_le_one (fun t ht=>native_raw_history_mixed_nonnegative n j i h ht))
  change (∫ t in (0:ℝ)..1,∑ j : RawProxyFace n h,∑ i : Fin 3,F j.val i t)+
    (∫ t in (0:ℝ)..1,∑ j : RawProxyFace n h,∑ i : Fin 3,G j.val i t) ≤ _
  rw [hDecomp F hF,hDecomp G hG,add_comm,←Finset.sum_add_distrib]
  simp only [←Finset.sum_add_distrib]
  exact Finset.sum_le_sum_of_subset_of_nonneg hInc (fun j _ _=> Finset.sum_nonneg (fun i _=>hPos j i))

#print axioms eventually_native_raw_proxy_active_error_amount_le
end
end JSP960.TrueFourCycle
