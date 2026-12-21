module

-- Unverified source: conditional finite actual→same-proxy endpoint at the common cut.
public import TrueFourCycleRawProxyNonlinearBound
public import TrueFourCycleRawProxyNativeWindowCaps
public import TrueFourCycleRawProxyNativeErrorRoster
public import TrueFourCycleRawProxyTerminalRank
@[expose] public section

/-! Applies the deterministic nonlinear comparison to the literal
guarded accepted prefix. The hypotheses are the same reference
witness's ODE and safety, the neutral cap, and an ordinary live-row
bound. No comparison to a private product is used in this file. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookJointSurvival JSP960.BookSingleSurvival.PrefixMixture JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open MeasureTheory Set Filter Finset
open scoped Topology BigOperators Interval Classical
noncomputable section

theorem raw_proxy_full_marginal_mem_unit (S : Finset Offer) (G : Graph) (e : Edge) (t : ℝ) :
    rawResourceMarginal S G e t ∈ Icc (0:ℝ) 1 := by
  let μ : Measure (S→ℝ) := PriorityClockLaw.clockMeasure clockMeasure
  letI : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
  letI : IsProbabilityMeasure μ := by unfold μ PriorityClockLaw.clockMeasure; infer_instance
  let F (x : S→ℝ) := offSurvival S.toList (rosterClock S x) G e t
  have hF : Integrable F μ := integrable_scan_bit μ (measurable_offSurvival_array S G e t)
  have hB (x : S→ℝ) : F x∈Icc (0:ℝ) 1 := by unfold F offSurvival pind; split <;> norm_num
  change (∫ x,F x ∂μ)∈Icc (0:ℝ) 1
  exact ⟨integral_nonneg (fun x=>(hB x).1),
    (integral_mono hF (integrable_const (1:ℝ)) (fun x=>(hB x).2)).trans_eq (by simp)⟩

theorem native_raw_proxy_full_initial (n : ℕ) (h : PrefixTrace (lowerCommonSteps n))
    (hG : (rawProxyHost n h).Nodup) (a : RawProxyEdge n h) :
    nativeRawProxyFull n h a.val 0=1 := by
  have ha : a.val∈rawProxyHost n h := List.mem_toFinset.mp a.property
  have hI := rawResourceMarginal_integral (rawProxyFaces n h) (rawProxyHost n h) hG a.val
    (show (0:ℝ)≤1 from zero_le_one)
  change pind (a.val∈rawProxyHost n h)-nativeRawProxyFull n h a.val 0= _ at hI
  have h₀ : 1-nativeRawProxyFull n h a.val 0=0 := by
    simpa only [pind,if_pos ha,Set.Ioc_self,MeasureTheory.setIntegral_empty,Finset.sum_const_zero] using hI
  linarith only [h₀]

structure RawProxyNativeWindow (n : ℕ) (h : PrefixTrace (lowerCommonSteps n)) (D : ℝ)
    (x : ℝ→RawProxyState n h) : Prop where
  initial : x 0=(fun _=>1,fun _ _=>0)
  cont : ContinuousOn x (Icc (0:ℝ) 1)
  ode : ∀ t∈Ioo (0:ℝ) 1,HasDerivAt x (rawProxyRefField n h t (x t)) t
  rootCap : ∀ t∈Icc (0:ℝ) 1,∀ a,(x t).1 a∈Icc 0 (2*rawProxyPhysicalProfile D t)
  omitCap : ∀ t∈Icc (0:ℝ) 1,∀ a j,rawProxyRefO n h x t a j∈Icc 0 (2*rawProxyPhysicalProfile D t)
  den : ∀ t∈Icc (0:ℝ) 1,∀ a j,(1:ℝ)/2≤1-(x t).2 a j-
    rawProxyRefNeutralPrimitive (rawProxyRefC n h) t a j

set_option maxHeartbeats 9000000 in
theorem eventually_native_raw_proxy_comparison_weighted :
    ∀ᶠ n : ℕ in atTop,∀ (h : PrefixTrace (lowerCommonSteps n))
      (x : ℝ→RawProxyState n h) {D : ℝ}, 8≤D →
      (rawProxyHost n h).Nodup →
      traceGood (nativeC4Strong n) 0 (physicalCompleteGraph n) h →
      RawProxyNativeWindow n h D x →
      (∀ a,rawProxyWeightedRow (rawProxyRefIncidence n h) (fun _=>1) a≤2*D) →
      (∀ t∈Icc (0:ℝ) 1,∀ a j,|rawProxyRefC n h t a j|≤D⁻¹) →
      (∑ a : RawProxyEdge n h,|nativeRawProxyFull n h a.val 1-(x 1).1 a|)≤
        180072*Real.exp (2000000*(D*rawProxyPrimitive (fun t=>rawProxyPhysicalProfile D t^2) 1+1))*
          nativeRawProxyErrorAmount n h := by
  filter_upwards [eventually_native_raw_proxy_history_difference,
    eventually_native_raw_proxy_source_slots_continuous,eventually_native_raw_histories_continuous,
    eventually_native_raw_error_continuous_on_square,eventually_native_raw_proxy_active_error_amount_le]
    with n hGate hSlots hHistory hErr hRoster
  intro h x D hD hG hGood hWin hDrow hCcap
  let f := rawProxyRefIncidence n h
  let q := rawProxyPhysicalProfile D
  let b := rawProxyPhysicalPhase D/D
  let r (t : ℝ) (a : RawProxyEdge n h) := nativeRawProxyFull n h a.val t
  let z (t : ℝ) (a : RawProxyEdge n h) := (x (rawProxyUnitClip t)).1 a
  let L (t : ℝ) (j : RawProxyFace n h) (i : Fin 3) := rawProxyNativeL n j.val i h t
  let M (t : ℝ) (j : RawProxyFace n h) (i : Fin 3) :=
    rawProxyRefO n h x (rawProxyUnitClip t) (f j i) j
  let C (t : ℝ) (j : RawProxyFace n h) (i : Fin 3) := rawProxyNativeC n j.val i h t
  let A (t : ℝ) (j : RawProxyFace n h) (i : Fin 3) := nativeRawProxyHistorySignedError n j.val i h t
  let B (t : ℝ) (j : RawProxyFace n h) (i : Fin 3) := nativeRawHistoryMixed n j.val i h t
  let E (t : ℝ) (j : RawProxyFace n h) (i : Fin 3) :=
    nativeSourceOrderedEqualError n j.val (nativePhysicalRoleSwap i) (rawProxyUnitClip t) h
  let J := rawProxyRefJ n h x
  let w (t : ℝ) (j : RawProxyFace n h) := rawPhysicalAcceptanceMean (rawProxyFaces n h) (rawProxyHost n h) j.val t
  have hD₀ : 0<D := by linarith only [hD]
  have hD₁ : 1≤D := by linarith only [hD]
  have hΨC (a : RawProxyEdge n h) (j : RawProxyFace n h) :
      Continuous (fun p : ℝ×ℝ=>rawProxyRefΨ n h p.1 p.2 a j) ∧
        Continuous (fun t=>rawProxyRefC n h t a j) :=
    hSlots j.val (rawProxyRefRole n h a j) h
  have hO := native_raw_proxy_reference_omitted_continuousOn n h x hWin.cont
    (fun a j=>(hΨC a j).1) (fun a j=>(hΨC a j).2) hWin.den
  have hq := raw_proxy_physical_profile_continuous hD₀.le
  have hRc (a : RawProxyEdge n h) : Continuous (fun t=>r t a) :=
    continuous_iff_continuousAt.mpr (fun t=>native_raw_physical_marginal_continuousAt _ _ _ t)
  have hZc (a : RawProxyEdge n h) : Continuous (fun t=>z t a) :=
    ((continuous_apply a).comp_continuousOn hWin.cont.fst).comp_continuous
      raw_proxy_unit_clip_continuous raw_proxy_unit_clip_mem
  have hLc (j : RawProxyFace n h) (i : Fin 3) : Continuous (fun t=>L t j i) :=
    continuous_iff_continuousAt.mpr (fun t=>native_raw_physical_marginal_continuousAt _ _ _ t)
  have hMc (j : RawProxyFace n h) (i : Fin 3) : Continuous (fun t=>M t j i) :=
    (hO (f j i) j).comp_continuous raw_proxy_unit_clip_continuous raw_proxy_unit_clip_mem
  have hBc (j : RawProxyFace n h) (i : Fin 3) : Continuous (fun t=>B t j i) :=
    (hHistory j.val i h).1
  have hEc (j : RawProxyFace n h) (i : Fin 3) : Continuous (fun t=>E t j i) := by
    have hD := raw_proxy_unit_clip_continuous.prodMk raw_proxy_unit_clip_continuous
    have H := (hErr j.val (nativePhysicalRoleSwap i) h).comp_continuous hD
      (fun t=>⟨raw_proxy_unit_clip_mem t,raw_proxy_unit_clip_mem t⟩)
    have he :
        ((fun w : ℝ×ℝ=>nativeSourceMixedError n j.val (nativePhysicalRoleSwap i) w.1 w.2 h) ∘
          (fun t : ℝ=>(rawProxyUnitClip t,rawProxyUnitClip t))) = (fun t=>E t j i) := by
      funext t
      change nativeSourceMixedError n j.val (nativePhysicalRoleSwap i)
        (rawProxyUnitClip t) (rawProxyUnitClip t) h =
        nativeSourceOrderedEqualError n j.val (nativePhysicalRoleSwap i) (rawProxyUnitClip t) h
      rw [native_mixed_error_diagonal]
    rw [←he]
    exact H
  have hInitial : r 0=z 0 := by
    funext a
    rw [show r 0 a=1 from native_raw_proxy_full_initial n h hG a]
    unfold z
    rw [raw_proxy_unit_clip_eq (show (0:ℝ)∈Set.Icc (0:ℝ) 1 from ⟨le_rfl,zero_le_one⟩),hWin.initial]
  have hR (t : ℝ) (a : RawProxyEdge n h) : r t a∈Icc (0:ℝ) 1 :=
    raw_proxy_full_marginal_mem_unit _ _ _ _
  have hL (t : ℝ) (j : RawProxyFace n h) (i : Fin 3) : L t j i∈Icc (0:ℝ) 1 :=
    raw_proxy_full_marginal_mem_unit _ _ _ _
  have hZ (t : ℝ) (ht : t∈Icc (0:ℝ) 1) (a : RawProxyEdge n h) : z t a∈Icc 0 (2*q t) := by
    simpa only [z,q,raw_proxy_unit_clip_eq ht] using hWin.rootCap t ht a
  have hM (t : ℝ) (ht : t∈Icc (0:ℝ) 1) (j : RawProxyFace n h) (i : Fin 3) : M t j i∈Icc 0 (2*q t) := by
    simpa only [M,q,raw_proxy_unit_clip_eq ht] using hWin.omitCap t ht (f j i) j
  have hC₀ (t : ℝ) (ht : t∈Icc (0:ℝ) 1) (j : RawProxyFace n h) (i : Fin 3) : |C t j i|≤D⁻¹ := by
    simpa only [C,f,rawProxyRefC,raw_proxy_ref_role_incidence] using hCcap t ht (f j i) j
  have hShift (t : ℝ) (ht : t∈Icc (0:ℝ) 1) (j : RawProxyFace n h) (i : Fin 3) :
      r t (f j i)≤L t j i ∧ L t j i≤r t (f j i)+w t j := by
    have hE : (nativeOrderedTriangleRoot j.val i).val∈j.val.edges :=
      mem_faceEdges.mp (nativeOrderedTriangleRoot j.val i).property
    have hB := raw_proxy_gate_shift_in_actual_acceptance (rawProxyFaces n h) j.val j.property
      (rawProxyHost n h) hG hE ht.2
    change L t j i-r t (f j i)∈Icc 0 (w t j) at hB
    exact ⟨by linarith only [hB.1],by linarith only [hB.2]⟩
  have hWRow (t : ℝ) (ht : t∈Icc (0:ℝ) 1) (a : RawProxyEdge n h) :
      rawProxyWeightedRow f (w t) a≤1 :=
    raw_proxy_physical_true_acceptance_row (rawProxyHost n h) (rawProxyFaces n h)
      (raw_proxy_faces_eligible n h) hG a ht.2
  have hJ₀ (t : ℝ) (ht : t∈Icc (0:ℝ) 1) (j : RawProxyFace n h) (i : Fin 3) : J t j i≤1/2 := by
    have h := hWin.den t ht (f j i) j
    unfold J rawProxyRefJ
    linarith only [h]
  have hJ₁ (t : ℝ) (ht : t∈Icc (0:ℝ) 1) (j : RawProxyFace n h) (i : Fin 3) : |J t j i|≤5*b :=
    native_raw_proxy_reference_J_bound n h x hD hWin.initial hWin.cont hO
      (fun a j=>(hΨC a j).2) hWin.ode hWin.omitCap hCcap ht j i
  have hGG (t : ℝ) (ht : t∈Icc (0:ℝ) 1) (j : RawProxyFace n h) (i : Fin 3) :
      (1-J t j i)*(L t j i-r t (f j i)-(M t j i-z t (f j i))) =
        A t j i+J t j i*(r t (f j i)-z t (f j i))+
        L t j i*(∫ s in (0:ℝ)..t,
          L s j (nativeNeutralRootPerm.symm i)*L s j (nativeNeutralRootPerm i)-
          M s j (nativeNeutralRootPerm.symm i)*M s j (nativeNeutralRootPerm i)) := by
    have H := hGate h x hG hGood hWin.initial hWin.cont hO hWin.ode t ht j i (hJ₀ t ht j i)
    dsimp only at H
    have hInt :
        (∫ s in (0:ℝ)..t,L s j (nativeNeutralRootPerm.symm i)*L s j (nativeNeutralRootPerm i)-
          M s j (nativeNeutralRootPerm.symm i)*M s j (nativeNeutralRootPerm i)) =
        ∫ s in (0:ℝ)..t,L s j (nativeNeutralRootPerm.symm i)*L s j (nativeNeutralRootPerm i)-
          rawProxyRefO n h x s (f j (nativeNeutralRootPerm.symm i)) j*
          rawProxyRefO n h x s (f j (nativeNeutralRootPerm i)) j := by
      rw [intervalIntegral.integral_of_le ht.1,intervalIntegral.integral_of_le ht.1]
      apply setIntegral_congr_fun measurableSet_Ioc
      intro s hs
      simp only [M,raw_proxy_unit_clip_eq ⟨hs.1.le,hs.2.trans ht.2⟩]
    rw [hInt]
    simpa only [r,z,L,M,f,J,A,raw_proxy_unit_clip_eq ht] using H
  have hDeriv (t : ℝ) (ht : t∈Ioo (0:ℝ) 1) (a : RawProxyEdge n h) :
      HasDerivAt (fun s=>r s a-z s a)
        (rawProxySlotRow f (fun j i=>-(rawProxyTriple (L t) j-rawProxyTriple (M t) j+
             E t j i+C t j i*(L t j i-M t j i))) a) t := by
    let F := fun s=>nativeRawProxyFull n h a.val s-(x s).1 a
    have ht' := Ioo_subset_Icc_self ht
    have H := native_raw_proxy_true_minus_ref_root n h x hG hGood ht (hWin.ode t ht) a
    have HH : HasDerivAt F
        (rawProxySlotRow f (fun j i=>-(rawProxyTriple (L t) j-rawProxyTriple (M t) j+
          E t j i+C t j i*(L t j i-M t j i))) a) t := by
      simpa only [F,f,L,M,E,C,raw_proxy_unit_clip_eq ht'] using H
    apply HH.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    simp only [F,r,z,raw_proxy_unit_clip_eq (Ioo_subset_Icc_self hs)]
  have hNCompare := raw_proxy_nonlinear_terminal_comparison f (fun _=>nativeNeutralRootPerm)
    (fun _=>nativeNeutralRootPerm.symm) r z L M C A B E J w q hRc hZc hLc hMc hBc hEc hq hInitial
    hD₀ (raw_proxy_physical_phase_budget hD₀) (fun t _=>raw_proxy_physical_profile_unit hD₀.le t)
    (fun t _ a=>(hR t a).1) hZ (fun t _ j i=> hL t j i) hShift hM
    (fun t _ j=>raw_physical_acceptance_mem_unit _ _ _ t) hDrow hWRow hC₀
    (fun t ht j i=>raw_proxy_neutral_cap_reference_square hD₁ ht (hC₀ t ht j i)) hJ₀ hJ₁
    (fun t ht j i=>native_raw_proxy_signed_history_error_majorized n j.val i h ht) hGG hDeriv
  have h₁ : (1:ℝ)∈Set.Icc (0:ℝ) 1 := ⟨zero_le_one,le_rfl⟩
  have hFinal : (∑ a : RawProxyEdge n h,|nativeRawProxyFull n h a.val 1-(x 1).1 a|) ≤
      180072*Real.exp (2000000*(D*rawProxyPrimitive (fun t=>rawProxyPhysicalProfile D t^2) 1+1))*
        (rawProxyPrimitive (nativeRawProxyActiveMixedError n h) 1+
          rawProxyPrimitive (nativeRawProxyActiveEqualError n h) 1) := by
    dsimp only at hNCompare
    simpa only [r,z,raw_proxy_unit_clip_eq h₁,q,B,E,nativeRawProxyActiveMixedError,
      nativeRawProxyActiveEqualError,nativeRawHistoryEqual] using hNCompare
  exact hFinal.trans (mul_le_mul_of_nonneg_left (hRoster h) (by positivity))

#print axioms eventually_native_raw_proxy_comparison_weighted
end
end JSP960.TrueFourCycle
