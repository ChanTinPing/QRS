module

-- Unverified source: literal Eq. (15) with the constructed proxy history state.
public import TrueFourCycleRawProxyNativeReferenceHistory
@[expose] public section

/-! No abstract mixed recurrence is assumed for the raw process.
Its disable-one identity supplies the true history, while the
reference history in the very same chart follows by FTC. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open MeasureTheory Set Filter intervalIntegral
open scoped Topology BigOperators Interval Classical
noncomputable section

def rawProxyRefJ (n : ℕ) (h : PrefixTrace (lowerCommonSteps n))
    (x : ℝ→RawProxyState n h) (t : ℝ) (j : RawProxyFace n h) (i : Fin 3) : ℝ :=
  let e := rawProxyRefIncidence n h j i
  (x t).2 e j+rawProxyRefNeutralPrimitive (rawProxyRefC n h) t e j

theorem eventually_native_raw_proxy_history_difference :
    ∀ᶠ n : ℕ in atTop,∀ (h : PrefixTrace (lowerCommonSteps n))
      (x : ℝ→RawProxyState n h),
      (rawProxyHost n h).Nodup →
      traceGood (nativeC4Strong n) 0 (physicalCompleteGraph n) h →
      x 0=(fun _=>1,fun _ _=>0) → ContinuousOn x (Icc (0:ℝ) 1) →
      (∀ a k,ContinuousOn (fun t=>rawProxyRefO n h x t a k) (Icc (0:ℝ) 1)) →
      (∀ t∈Ioo (0:ℝ) 1,HasDerivAt x (rawProxyRefField n h t (x t)) t) →
      ∀ t∈Icc (0:ℝ) 1,∀ (j : RawProxyFace n h) (i : Fin 3),
      let f := rawProxyRefIncidence n h j
      let R := fun e : RawProxyEdge n h=>nativeRawProxyFull n h e.val t
      let L := fun s k=>rawProxyNativeL n j.val k h s
      let M := fun s k=>rawProxyRefO n h x s (f k) j
      let Δ := R (f i)-(x t).1 (f i)
      let G := L t i-R (f i)-(M t i-(x t).1 (f i))
      let J := rawProxyRefJ n h x t j i
      let A := nativeRawProxyHistorySignedError n j.val i h t
      J≤1/2 →
      (1-J)*G = A+J*Δ+L t i*(∫ s in (0:ℝ)..t,
        L s (nativeNeutralRootPerm.symm i)*L s (nativeNeutralRootPerm i)-
        M s (nativeNeutralRootPerm.symm i)*M s (nativeNeutralRootPerm i)) := by
  filter_upwards [eventually_native_raw_proxy_history_cells] with n hRaw
  intro h x hG hGood h0 hX hO hDiff t ht j i f R L M Δ G J A hJ
  let e := f i
  let P := ∫ s in (0:ℝ)..t,rawProxyNativeΨ n j.val i h t s
  let K := ∫ s in (0:ℝ)..t,rawProxyNativeC n j.val i h s
  let H := fun s=>L s (nativeNeutralRootPerm i)*L s (nativeNeutralRootPerm.symm i)
  let I := fun s=>M s (nativeNeutralRootPerm i)*M s (nativeNeutralRootPerm.symm i)
  have hP : rawProxyRefMixedPrimitive (rawProxyRefΨ n h) t e j=P := by
    unfold rawProxyRefMixedPrimitive rawProxyRefΨ P e
    simp only [show f=rawProxyRefIncidence n h j from rfl,raw_proxy_ref_role_incidence]
  have hK : rawProxyRefNeutralPrimitive (rawProxyRefC n h) t e j=K := by
    unfold rawProxyRefNeutralPrimitive rawProxyRefC K e
    simp only [show f=rawProxyRefIncidence n h j from rfl,raw_proxy_ref_role_incidence]
  have hI : (x t).2 e j=∫ s in (0:ℝ)..t,I s :=
    native_raw_proxy_reference_history_integral n h x j i h0 hX hO hDiff ht
  have hJ' : J=(x t).2 e j+K := by
    unfold J rawProxyRefJ
    rw [←hK]
  have hDen : 1-J≠0 := by linarith only [hJ]
  have hMfrac : M t i=((x t).1 e+P)/(1-J) := by
    unfold M rawProxyRefO rawProxyRefOrdinaryOmitted
    rw [hP,hJ',hK]
    congr 1
    ring
  have hRef : M t i-(x t).1 e=P+M t i*((∫ s in (0:ℝ)..t,I s)+K) := by
    have Ht := (div_eq_iff hDen).mp hMfrac.symm
    rw [hJ',hI] at Ht
    nlinarith only [Ht]
  have hTrue : L t i-R e=P+A+L t i*((∫ s in (0:ℝ)..t,H s)+K) :=
    hRaw j.val i h ht hGood hG j.property
  have h₁ := raw_proxy_gate_difference_identity hTrue hRef
  have hLcont (k : Fin 3) : Continuous (fun s=>L s k) :=
    continuous_iff_continuousAt.mpr (fun s=>native_raw_physical_marginal_continuousAt _ _ _ _)
  have hHc : Continuous H := (hLcont _).mul (hLcont _)
  have hIc : ContinuousOn I (Icc (0:ℝ) 1) := (hO _ _).mul (hO _ _)
  have hS : Icc (0:ℝ) t⊆Icc 0 1 := fun _ hs=>⟨hs.1,hs.2.trans ht.2⟩
  have hHi : IntervalIntegrable H volume 0 t := hHc.intervalIntegrable 0 t
  have hIi : IntervalIntegrable I volume 0 t := (hIc.mono hS).intervalIntegrable_of_Icc ht.1
  have hInt := intervalIntegral.integral_sub hHi hIi
  have hProduct : (fun s=>H s-I s) =
      fun s=>L s (nativeNeutralRootPerm.symm i)*L s (nativeNeutralRootPerm i)-
           M s (nativeNeutralRootPerm.symm i)*M s (nativeNeutralRootPerm i) := by
    funext s
    unfold H I
    ring
  rw [hProduct] at hInt
  rw [←hInt] at h₁
  have hJJ : (∫ s in (0:ℝ)..t,I s)+K=J := (hJ'.trans (congrArg (fun a=>a+K) hI)).symm
  rw [hJJ] at h₁
  exact h₁

#print axioms eventually_native_raw_proxy_history_difference
end
end JSP960.TrueFourCycle
