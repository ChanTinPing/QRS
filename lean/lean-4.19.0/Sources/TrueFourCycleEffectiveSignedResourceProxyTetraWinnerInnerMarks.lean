module

public import TrueFourCycleEffectiveSignedResourceProxyTetraMarkClip
@[expose] public section

namespace JSP960.TrueFourCycle
open Set MeasureTheory intervalIntegral
noncomputable section

/-- Exact average of the fixed-mark inclusion–exclusion expression over
the two rival marks, before integrating the focal winner's mark. -/
theorem effective_proxy_tetra_winner_inner_marks (P R S : ℝ→ℝ)
    (hPc : Continuous P) (hRc : Continuous R) (hSc : Continuous S)
    {x : ℝ} (hx : x∈Icc (0:ℝ) 1) :
    (∫ y in (0:ℝ)..1,∫ z in (0:ℝ)..1,
      1-(if y<x then R y*P y else 0)-(if z<x then S z*P z else 0)+
        (if y<x ∧ z<x then R y*S z*P (max y z) else 0)) =
    1-effectiveProxyTetraRival1 P R x-effectiveProxyTetraRival1 P S x+
      effectiveProxyTetraRival2 P R S x := by
  let L : ℝ→ℝ := fun y=>if y<x then R y*P y else 0
  let Q : ℝ→ℝ := fun z=>if z<x then S z*P z else 0
  let K : ℝ→ℝ→ℝ := fun y z=>R y*S z*P (max y z)
  have hK : Continuous (Function.uncurry K) :=
    ((hRc.comp continuous_fst).mul (hSc.comp continuous_snd)).mul
      (hPc.comp (continuous_fst.max continuous_snd))
  have hKz (y : ℝ) : Continuous (K y) :=
    hK.comp ((continuous_const (y:=y)).prodMk continuous_id)
  have hKy : Continuous (fun y =>∫ z in (0:ℝ)..x,K y z) := by
    have H := continuous_parametric_integral_of_continuous (μ:=volume) hK
      (isCompact_Icc : IsCompact (Icc (0:ℝ) x))
    simpa only [Function.uncurry_apply_pair, integral_Icc_eq_integral_Ioc,
      ←intervalIntegral.integral_of_le hx.1] using H
  let B : ℝ→ℝ := fun y=> if y<x then (∫ z in (0:ℝ)..x,K y z) else 0
  have hQI : IntervalIntegrable Q volume 0 1 :=
    effective_proxy_tetra_clip_integrable _ (hSc.mul hPc) x
  have hLI : IntervalIntegrable L volume 0 1 :=
    effective_proxy_tetra_clip_integrable _ (hRc.mul hPc) x
  have hBI : IntervalIntegrable B volume 0 1 :=
    effective_proxy_tetra_clip_integrable _ hKy x
  have hRow (y : ℝ) :
      (∫ z in (0:ℝ)..1,1-L y-Q z+(if y<x ∧ z<x then K y z else 0))=
      1-L y-effectiveProxyTetraRival1 P S x+B y := by
    have hFourth : (fun z=>if y<x ∧ z<x then K y z else 0) =
      (fun z=>if y<x then (if z<x then K y z else 0) else 0) := by
      ext z
      by_cases h : y<x <;> simp [h]
    have hFourthI : IntervalIntegrable (fun z=>if y<x ∧ z<x then K y z else 0) volume 0 1 := by
      rw [hFourth]
      by_cases h : y<x
      · simpa only [h,ite_true] using effective_proxy_tetra_clip_integrable (K y) (hKz y) x
      · simp [h]
    have hConst : IntervalIntegrable (fun _ : ℝ=>1-L y) volume 0 1 :=
      _root_.intervalIntegrable_const
    rw [intervalIntegral.integral_add (hConst.sub hQI) hFourthI,
      intervalIntegral.integral_sub hConst hQI,intervalIntegral.integral_const,
      effective_proxy_tetra_strict_mark_clip (fun z=>S z*P z) hx]
    rw [hFourth]
    by_cases h : y<x
    · simp only [h,ite_true]
      rw [effective_proxy_tetra_strict_mark_clip (K y) hx]
      simp [B,h,effectiveProxyTetraRival1]
    · simp [B,h,effectiveProxyTetraRival1]
  change (∫ y in (0:ℝ)..1,∫ z in (0:ℝ)..1,1-L y-Q z+(if y<x ∧ z<x then K y z else 0))=_
  simp_rw [hRow]
  have h1 : IntervalIntegrable (fun _ : ℝ=>(1:ℝ)) volume 0 1 :=
    _root_.intervalIntegrable_const
  have h2 : IntervalIntegrable (fun _ : ℝ=>effectiveProxyTetraRival1 P S x) volume 0 1 :=
    _root_.intervalIntegrable_const
  rw [intervalIntegral.integral_add ((h1.sub hLI).sub h2) hBI,
    intervalIntegral.integral_sub (h1.sub hLI) h2,intervalIntegral.integral_sub h1 hLI,
    intervalIntegral.integral_const,intervalIntegral.integral_const]
  rw [effective_proxy_tetra_strict_mark_clip (fun y=>R y*P y) hx,
    effective_proxy_tetra_strict_mark_clip (fun y=>∫ z in (0:ℝ)..x,K y z) hx]
  simp [effectiveProxyTetraRival1,effectiveProxyTetraRival2,K]

#print axioms effective_proxy_tetra_winner_inner_marks
end
end JSP960.TrueFourCycle

