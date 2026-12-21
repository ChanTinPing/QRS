module

public import TrueFourCycleEffectiveSignedResourceProxyTetraWinnerProductProbability
@[expose] public section

namespace JSP960.TrueFourCycle
open Set MeasureTheory intervalIntegral
noncomputable section

/-- The focal strict horizon condition under the full independent
uniform mark law is exactly implemented by the truncated outer mark
measure, since only that one uniform coordinate is clipped. -/
theorem effective_tetra_winner_strict_focal
    (μ : Measure EffectiveTetraOtherLives) [IsProbabilityMeasure μ]
    {t : ℝ} (ht : t∈Icc (0:ℝ) 1) :
    let ν := volume.restrict (Ioc (0:ℝ) 1)
    let Λ := (ν.prod (ν.prod ν)).prod μ
    let Λt := ((volume.restrict (Ioc (0:ℝ) t)).prod (ν.prod ν)).prod μ
    Λ.real (effectiveTetraWinnerSet ∩ {w | w.1.1<t})=Λt.real effectiveTetraWinnerSet := by
  intro ν Λ Λt
  let V : Set ((ℝ×ℝ×ℝ)×EffectiveTetraOtherLives) := (Iio t ×ˢ univ) ×ˢ univ
  have hV : {w : (ℝ×ℝ×ℝ)×EffectiveTetraOtherLives | w.1.1<t}=V := by
    ext w
    simp [V]
  have hClip : ν.restrict (Iio t)=volume.restrict (Ioc 0 t) := by
    unfold ν
    rw [Measure.restrict_restrict measurableSet_Iio]
    have hSet : Iio t ∩ Ioc (0:ℝ) 1 = Ioo 0 t := by
      ext y
      simp only [mem_inter_iff,mem_Iio,mem_Ioc,mem_Ioo]
      constructor
      · rintro ⟨hy,hy₀,_⟩
        exact ⟨hy₀,hy⟩
      · rintro ⟨hy₀,hy⟩
        exact ⟨hy,hy₀,hy.le.trans ht.2⟩
    exact (congrArg (volume.restrict) hSet).trans (Measure.restrict_congr_set Ioo_ae_eq_Ioc)
  have hΛ : Λ.restrict V=Λt := by
    unfold Λ V Λt
    rw [←Measure.prod_restrict,←Measure.prod_restrict,Measure.restrict_univ,
      Measure.restrict_univ,hClip]
  rw [hV,←hΛ]
  simp only [Measure.real,Measure.restrict_apply effective_tetra_winner_measurable]

#print axioms effective_tetra_winner_strict_focal
end
end JSP960.TrueFourCycle

