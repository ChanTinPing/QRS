module

public import TrueFourCycleEffectiveSharedSpokePhaseFactorial
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix MeasureTheory Finset Set
open scoped BigOperators
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem effective_spoke_signed_phase_cutoff
    (l r : Bool) (F G : ℝ→EffectiveEucEnd I) (C : ℝ×ℝ→Matrix I I ℝ)
    (hF : Continuous F) (hG : Continuous G) (hC : Continuous C)
    {A B U V H : ℝ} (hA : 0≤A) (hB : 0≤B) (hU : 0≤U) (hV : 0≤V) (hH : 0≤H)
    (hUF : ∀ a,‖F a‖≤U) (hVG : ∀ b,‖G b‖≤V)
    (hCore : ∀ z∈Ioc 0 A ×ˢ Ioc 0 B,‖effectiveMatrixCLM (I:=I) (C z)‖≤H)
    (u v : I) {K : ℕ} (hK : 2≤K) :
    let μ := (volume.restrict (Ioc 0 A)).prod (volume.restrict (Ioc 0 B))
    let f := fun (p : ℕ×ℕ) (z : ℝ×ℝ)=>
      (effectiveOperatorMatrix (orderedLinkDyson l z.1 F (fun _=>1) p.1 A) *
        C z*(effectiveOperatorMatrix (orderedLinkDyson r z.2 G (fun _=>1) p.2 B))ᵀ) u v
    |(∫ z,∑ p∈Finset.range K ×ˢ Finset.range K,f p z ∂μ) -
      (∫ z,∑ p∈effectiveSharedLengthIndex K,f p z ∂μ)| ≤
      (A*B)*((Real.sqrt (Fintype.card I : ℝ)*‖(1 : EffectiveEucEnd I)‖^2*H) *
        Real.exp (2*(U*A+V*B))/(2:ℝ)^(K-1)) := by
  dsimp only
  let μ := (volume.restrict (Ioc (0:ℝ) A)).prod (volume.restrict (Ioc (0:ℝ) B))
  let f := fun (p : ℕ×ℕ) (z : ℝ×ℝ)=>
    (effectiveOperatorMatrix (orderedLinkDyson l z.1 F (fun _=>1) p.1 A) *
      C z*(effectiveOperatorMatrix (orderedLinkDyson r z.2 G (fun _=>1) p.2 B))ᵀ) u v
  have hT : Continuous (fun M : Matrix I I ℝ=>Mᵀ) := by
    exact continuous_pi (fun i=>continuous_pi (fun j=>(continuous_apply i).comp (continuous_apply j)))
  have hInt (p : ℕ×ℕ) : Integrable (f p) μ := by
    let L := fun z : ℝ×ℝ=>effectiveOperatorMatrix (orderedLinkDyson l z.1 F (fun _=>1) p.1 A)
    let R := fun z : ℝ×ℝ=>effectiveOperatorMatrix (orderedLinkDyson r z.2 G (fun _=>1) p.2 B)
    have hL : Continuous L := effective_operator_matrix_continuous.comp
      ((effective_ordered_dyson_joint_continuous l F _ hF continuous_const p.1).comp
        (continuous_fst.prodMk continuous_const))
    have hR : Continuous R := effective_operator_matrix_continuous.comp
      ((effective_ordered_dyson_joint_continuous r G _ hG continuous_const p.2).comp
        (continuous_snd.prodMk continuous_const))
    have hFp : Continuous (f p) :=
      (continuous_apply v).comp ((continuous_apply u).comp ((hL.mul hC).mul (hT.comp hR)))
    unfold μ
    rw [Measure.prod_restrict]
    exact (hFp.continuousOn.integrableOn_compact (μ:=volume.prod volume)
      (isCompact_Icc.prod isCompact_Icc)).mono_set (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have hMem : ∀ᵐ z ∂μ,z∈Ioc 0 A ×ˢ Ioc 0 B := by
    unfold μ
    rw [Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)
  have hbnd := effective_spoke_cutoff_finite_measure μ hK f (mul_nonneg hU hA)
    (mul_nonneg hV hB)
    (C:=Real.sqrt (Fintype.card I : ℝ)*‖(1 : EffectiveEucEnd I)‖^2*H) (by positivity)
    (fun p _=>hInt p)
    (hMem.mono (fun z hz p _=>effective_single_meeting_factorial_phase l r F G (C z) hF hG
      (by rw [abs_of_nonneg (sub_nonneg.mpr hz.1.2)]; linarith [hz.1.1])
      (by rw [abs_of_nonneg (sub_nonneg.mpr hz.2.2)]; linarith [hz.2.1])
      hU hV hUF hVG (hCore z hz) p u v))
  have hReal : μ.real univ=A*B := by
    unfold μ Measure.real
    rw [←Set.univ_prod_univ,Measure.prod_prod]
    simp [Real.volume_Ioc,hA,hB,ENNReal.toReal_mul]
  rw [hReal] at hbnd
  exact hbnd

#print axioms effective_spoke_signed_phase_cutoff
end
end JSP960.TrueFourCycle
