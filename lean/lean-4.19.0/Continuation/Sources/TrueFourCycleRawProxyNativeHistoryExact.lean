module

-- Unverified source: the actual one-gate identity with the literal proxy inputs.
public import TrueFourCycleRawProxyNativeGateChart
@[expose] public section

/-! Keep the true mixed error under the signed integral while its
absolute majorant is handled by the transferring triangle measure.
The real passive first-root coefficient remains outside the integral. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookJointSurvival JSP960.BookSingleSurvival.PrefixMixture JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open MeasureTheory Set Filter intervalIntegral
open scoped Topology BigOperators Interval
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
local instance (P : Prop) : Decidable P := Classical.propDecidable P

def nativeRawProxyFull (n : ℕ) (h : PrefixTrace (lowerCommonSteps n)) (e : Edge) (t : ℝ) : ℝ :=
  let G := host (physicalCompleteGraph n) h
  rawResourceMarginal (liveProposals (physicalCompleteOffers n) G) G e t

def nativeRawProxyHistorySignedError (n : ℕ) (T : Offer) (i : Fin 3)
    (h : PrefixTrace (lowerCommonSteps n)) : ℝ→ℝ :=
  rawProxyMovingIntegral (fun z=>nativeSourceMixedError n T (nativePhysicalRoleSwap i) z.1 z.2 h)

private theorem raw_proxy_history_integrals_fold {t ell : ℝ} (ht : 0 ≤ t)
    (R F P C E : ℝ → ℝ) (hF : Continuous F) (hP : Continuous P) (hC : Continuous C)
    (hE : IntervalIntegrable E volume 0 t)
    (hPt : ∀ s ∈ Ioc (0 : ℝ) t, R s = (ell * F s + P s + ell * C s) + E s) :
    (∫ s in Ioc (0 : ℝ) t, R s) =
      (∫ s in (0 : ℝ)..t, P s) + (∫ s in (0 : ℝ)..t, E s) +
        ell * ((∫ s in (0 : ℝ)..t, F s) + (∫ s in (0 : ℝ)..t, C s)) := by
  have hR : (∫ s in Ioc (0 : ℝ) t, R s) =
      ∫ s in (0 : ℝ)..t, (ell * F s + P s + ell * C s) + E s := by
    rw [intervalIntegral.integral_of_le ht]
    exact setIntegral_congr_fun measurableSet_Ioc hPt
  have hFI : IntervalIntegrable (fun s => ell * F s) volume 0 t :=
    ((continuous_const : Continuous (fun _ : ℝ => ell)).mul hF).intervalIntegrable _ _
  have hCI : IntervalIntegrable (fun s => ell * C s) volume 0 t :=
    ((continuous_const : Continuous (fun _ : ℝ => ell)).mul hC).intervalIntegrable _ _
  have hPI : IntervalIntegrable P volume 0 t := hP.intervalIntegrable _ _
  rw [hR, intervalIntegral.integral_add ((hFI.add hPI).add hCI) hE,
    intervalIntegral.integral_add (hFI.add hPI) hCI, intervalIntegral.integral_add hFI hPI,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  ring

set_option maxHeartbeats 500000 in
theorem eventually_native_raw_proxy_history_cells :
    ∀ᶠ n : ℕ in atTop,∀ (T : Offer) (i : Fin 3) (h : PrefixTrace (lowerCommonSteps n))
      {t : ℝ}, t∈Icc (0:ℝ) 1 →
      traceGood (nativeC4Strong n) 0 (physicalCompleteGraph n) h →
      (host (physicalCompleteGraph n) h).Nodup →
      T∈liveProposals (physicalCompleteOffers n) (host (physicalCompleteGraph n) h) →
      let L := fun s j=>rawProxyNativeL n T j h s
      let Ψ := fun s=>rawProxyNativeΨ n T i h t s
      let C := rawProxyNativeC n T i h
      let A := nativeRawProxyHistorySignedError n T i h t
      let H := ∫ s in (0:ℝ)..t,L s (nativeNeutralRootPerm i)*L s (nativeNeutralRootPerm.symm i)
      L t i-nativeRawProxyFull n h (nativeOrderedTriangleRoot T i).val t =
        (∫ s in (0:ℝ)..t,Ψ s)+A+L t i*(H+(∫ s in (0:ℝ)..t,C s)) := by
  filter_upwards [eventually_native_raw_error_continuous_on_square,
    eventually_native_raw_proxy_source_slots_continuous] with n hErr hFields
  intro T i h t ht hGood hG hT L Ψ C A H
  let G := host (physicalCompleteGraph n) h
  let S := liveProposals (physicalCompleteOffers n) G
  let e := (nativeOrderedTriangleRoot T i).val
  let F (s : ℝ) := L s (nativeNeutralRootPerm i)*L s (nativeNeutralRootPerm.symm i)
  let E (s : ℝ) := nativeSourceMixedError n T (nativePhysicalRoleSwap i) t s h
  have hElig : Eligible G T := (Finset.mem_filter.mp hT).2
  have hMem : e∈T.edges := mem_faceEdges.mp (nativeOrderedTriangleRoot T i).property
  have hG' : G.Nodup := hG
  have hR : L t i - nativeRawProxyFull n h e t =
      ∫ s in Ioc (0 : ℝ) t, rawGateMixedMean (S.erase T) T G e t s :=
    actual_single_gate_residual S T hT G hG' hMem ht.2
  have hL (j : Fin 3) : Continuous (fun s=>L s j) :=
    continuous_iff_continuousAt.mpr (fun s=>native_raw_physical_marginal_continuousAt (S.erase T) G
      (nativeOrderedTriangleRoot T j).val s)
  have hFc : Continuous F := (hL _).mul (hL _)
  have hFields' : Continuous (fun z : ℝ×ℝ => rawProxyNativeΨ n T i h z.1 z.2) ∧
      Continuous (rawProxyNativeC n T i h) := hFields T i h
  have hC : Continuous C := hFields'.2
  let pack (s : ℝ) : ℝ×ℝ := (t,s)
  have hTime : Continuous pack :=
    (continuous_const : Continuous (fun _ : ℝ => t)).prodMk (continuous_id : Continuous (fun s : ℝ => s))
  let Ψraw (z : ℝ×ℝ) : ℝ := rawProxyNativeΨ n T i h z.1 z.2
  have hΨraw : Continuous Ψraw := hFields'.1
  have hΨcomp : Continuous (Ψraw ∘ pack) := hΨraw.comp hTime
  have hΨc : Continuous Ψ := hΨcomp
  let Eraw (z : ℝ×ℝ) : ℝ := nativeSourceMixedError n T (nativePhysicalRoleSwap i) z.1 z.2 h
  have hErr' : ContinuousOn Eraw ((Icc (0 : ℝ) 1) ×ˢ Icc (0 : ℝ) 1) :=
    hErr T (nativePhysicalRoleSwap i) h
  have hBox : MapsTo pack (Icc (0 : ℝ) t) ((Icc (0 : ℝ) 1) ×ˢ Icc (0 : ℝ) 1) :=
    fun s hs => ⟨ht,⟨hs.1,hs.2.trans ht.2⟩⟩
  have hTimeOn : ContinuousOn pack (Icc (0 : ℝ) t) := hTime.continuousOn
  have hEcomp : ContinuousOn (Eraw ∘ pack) (Icc (0 : ℝ) t) := hErr'.comp hTimeOn hBox
  have hEs : ContinuousOn E (Icc (0 : ℝ) t) := hEcomp
  have hEc : IntervalIntegrable E volume 0 t := hEs.intervalIntegrable_of_Icc ht.1
  have hPoint (s : ℝ) (hs : s∈Ioc (0:ℝ) t) :
      rawGateMixedMean (S.erase T) T G e t s =
        (L t i*F s+Ψ s+L t i*C s)+E s :=
    native_raw_proxy_mixed_gate_cells n T i h ht ⟨hs.1.le,hs.2.trans ht.2⟩ hs.2 hGood hElig
  have hEq :=
    raw_proxy_history_integrals_fold (ell := L t i) ht.1
      (fun s => rawGateMixedMean (S.erase T) T G e t s) F Ψ C E hFc hΨc hC hEc hPoint
  have hA : A = ∫ s in (0 : ℝ)..t, E s :=
    raw_proxy_moving_integral_eq (fun z => nativeSourceMixedError n T (nativePhysicalRoleSwap i) z.1 z.2 h) ht
  have hCongr :
      (∫ s in (0 : ℝ)..t, Ψ s) + (∫ s in (0 : ℝ)..t, E s) +
          L t i * ((∫ s in (0 : ℝ)..t, F s) + (∫ s in (0 : ℝ)..t, C s)) =
      (∫ s in (0 : ℝ)..t, Ψ s) + A + L t i * (H + (∫ s in (0 : ℝ)..t, C s)) :=
    congrArg (fun y => (∫ s in (0 : ℝ)..t, Ψ s) + y +
      L t i * ((∫ s in (0 : ℝ)..t, F s) + (∫ s in (0 : ℝ)..t, C s))) hA.symm
  exact hR.trans (hEq.trans hCongr)

theorem native_raw_proxy_signed_history_error_majorized (n : ℕ) (T : Offer) (i : Fin 3)
    (h : PrefixTrace (lowerCommonSteps n)) {t : ℝ} (ht : t∈Icc (0:ℝ) 1) :
    |nativeRawProxyHistorySignedError n T i h t|≤nativeRawHistoryMixed n T i h t := by
  unfold nativeRawProxyHistorySignedError nativeRawHistoryMixed
  rw [raw_proxy_moving_integral_eq _ ht,raw_proxy_moving_integral_eq _ ht]
  exact intervalIntegral.abs_integral_le_integral_abs ht.1

theorem raw_proxy_reference_physical_history_integral
    {A B : ℝ→ℝ} {t : ℝ} (ht : t∈Icc (0:ℝ) 1)
    (hA : ContinuousOn A (Icc (0:ℝ) 1))
    (hB : ContinuousOn B (Icc (0:ℝ) 1)) (h0 : A 0=0)
    (hDiff : ∀ s∈Ioo (0:ℝ) 1,HasDerivAt A (B s) s) :
    A t=∫ s in (0:ℝ)..t,B s := by
  have hSub : Icc (0:ℝ) t⊆Icc 0 1 := fun _ hs=>⟨hs.1,hs.2.trans ht.2⟩
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 (hA.mono hSub)
    (fun s hs=>hDiff s ⟨hs.1,hs.2.trans_le ht.2⟩)
    ((hB.mono hSub).intervalIntegrable_of_Icc ht.1)
  simpa only [h0,sub_zero] using h.symm

#print axioms eventually_native_raw_proxy_history_cells
end
end JSP960.TrueFourCycle
