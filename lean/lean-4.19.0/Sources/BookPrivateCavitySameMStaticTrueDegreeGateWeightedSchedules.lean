module

public import BookPrivateCavitySameMStaticTrueDegreeGateProjectPositive
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.BookJointSurvival JSP960.PriorityClockLaw MeasureTheory Set
open scoped Classical BigOperators ENNReal
noncomputable section

theorem degree_gate_weighted_ranking {I : Type*} [Fintype I] {n : ℕ} (ν : Measure ℝ)
    [IsFiniteMeasure ν] [NoAtoms ν] (hn : Fintype.card I=n) (hPos : ν Set.univ≠0)
    (S : Finset (Fin n ≃ I)) :
    (Measure.pi fun _ : I=>ν) (rankingEvent S) =
      (ν Set.univ)^n*((S.card:ℝ≥0∞)*(n.factorial:ℝ≥0∞)⁻¹) := by
  let a := ν Set.univ
  let μ : Measure ℝ := a⁻¹ • ν
  have ha : a≠⊤ := measure_ne_top _ _
  letI : IsProbabilityMeasure μ := ⟨by
    dsimp only [μ]
    rw [Measure.smul_apply,smul_eq_mul]
    exact ENNReal.inv_mul_cancel hPos ha⟩
  letI : NoAtoms μ := ⟨fun x=>by
    dsimp only [μ]
    rw [Measure.smul_apply,measure_singleton,smul_zero]⟩
  have hScale : a • μ=ν := by
    dsimp [μ]
    rw [smul_smul,ENNReal.mul_inv_cancel hPos ha,one_smul]
  have hPi : (Measure.pi fun _ : I=>ν)=a^n • PriorityClockLaw.clockMeasure μ := by
    apply Measure.pi_eq
    intro S _
    rw [Measure.smul_apply,smul_eq_mul,PriorityClockLaw.clockMeasure,Measure.pi_pi]
    conv_rhs => arg 2; ext i; rw [←hScale,Measure.smul_apply,smul_eq_mul]
    rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,hn]
  rw [hPi,Measure.smul_apply,smul_eq_mul,measure_rankingEvent]

theorem degree_gate_pi_weight {I : Type*} [Fintype I] {μ : Measure ℝ} [IsFiniteMeasure μ]
    (w : ℝ→ℝ≥0∞) (hw : Measurable w) (hfin : (∫⁻ t,w t ∂μ)≠⊤) :
    (Measure.pi fun _ : I=>μ).withDensity (fun x=>∏ i,w (x i)) =
      Measure.pi (fun _ : I=>μ.withDensity w) := by
  let n := Fintype.card I
  let e : Fin n ≃ I := (Fintype.equivFin I).symm
  let F := MeasurableEquiv.piCongrLeft (fun _ : I=>ℝ) e
  have hF := measurePreserving_piCongrLeft (fun _ : I=>μ) e
  letI : IsFiniteMeasure (μ.withDensity w) := isFiniteMeasure_withDensity hfin
  have hG := measurePreserving_piCongrLeft (fun _ : I=>μ.withDensity w) e
  have hD := pi_fin_withDensity (fun _ : Fin n=>ℝ) (fun _=>μ) (fun _=>w) (fun _=>hw) (fun _=>hfin)
  have hm : Measurable (fun x : Fin n→ℝ=>∏ i,w (x i)) :=
    Finset.measurable_prod _ (fun i _=>hw.comp (measurable_pi_apply i))
  have hW : (fun x : Fin n→ℝ=>∏ i,w (x i)) ∘ F.symm = (fun x : I→ℝ=>∏ i,w (x i)) := by
    funext x
    exact Fintype.prod_equiv e (fun i=>w (F.symm x i)) (fun i=>w (x i)) (fun _=>rfl)
  have h' := congrArg (Measure.map F) hD
  rwa [withDensity_map_equiv F _ hm,hF.map_eq,hG.map_eq,hW] at h'

theorem degree_gate_weighted_schedules_upper {I : Type*} [Fintype I] {n : ℕ}
    (μ : Measure ℝ) [IsFiniteMeasure μ] [NoAtoms μ] (hn : Fintype.card I=n)
    (w : ℝ→ℝ≥0∞) (hw : Measurable w) (hPos : (∫⁻ t,w t ∂μ)≠0)
    (hFin : (∫⁻ t,w t ∂μ)≠⊤)
    (A : Set (I→ℝ)) (hA : MeasurableSet A) (S : Finset (Fin n ≃ I))
    (hCover : ∀ x∈A,Function.Injective x→x∈rankingEvent S) :
    (∫⁻ x in A,∏ i,w (x i) ∂(Measure.pi fun _ : I=>μ)) ≤
      (∫⁻ t,w t ∂μ)^n*((S.card:ℝ≥0∞)*(n.factorial:ℝ≥0∞)⁻¹) := by
  let ν := μ.withDensity w
  have hν : ν Set.univ = ∫⁻ t,w t ∂μ := by simp [ν,withDensity_apply _ MeasurableSet.univ]
  letI : IsFiniteMeasure ν := isFiniteMeasure_withDensity hFin
  letI : NoAtoms ν := ⟨fun x=>withDensity_absolutelyContinuous μ w (measure_singleton x)⟩
  rw [←withDensity_apply _ hA,degree_gate_pi_weight w hw hFin]
  change (Measure.pi fun _ : I=>ν) A ≤ _
  have hPosν : ν Set.univ≠0 := hν ▸ hPos
  let μ₀ := (ν Set.univ)⁻¹ • ν
  letI : IsProbabilityMeasure μ₀ := ⟨by
    dsimp only [μ₀]
    rw [Measure.smul_apply,smul_eq_mul]
    exact ENNReal.inv_mul_cancel hPosν (measure_ne_top _ _)⟩
  letI : NoAtoms μ₀ := ⟨fun x=>by
    dsimp only [μ₀]
    rw [Measure.smul_apply,measure_singleton,smul_zero]⟩
  have hπ : (Measure.pi fun _ : I=>ν)= (ν Set.univ)^n • PriorityClockLaw.clockMeasure μ₀ := by
    have hScale : (ν Set.univ) • μ₀=ν := by
      dsimp [μ₀]
      rw [smul_smul,ENNReal.mul_inv_cancel hPosν (measure_ne_top _ _),one_smul]
    apply Measure.pi_eq
    intro S _
    rw [Measure.smul_apply,smul_eq_mul,PriorityClockLaw.clockMeasure,Measure.pi_pi]
    conv_rhs => arg 2; ext i; rw [←hScale,Measure.smul_apply,smul_eq_mul]
    rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,hn]
  have hAe : ∀ᵐ x ∂(Measure.pi fun _ : I=>ν),Function.Injective x := by
    rw [hπ]
    exact (ae_injective μ₀).filter_mono Measure.smul_absolutelyContinuous.ae_le
  calc
    _ ≤ (Measure.pi fun _ : I=>ν) (rankingEvent S) := measure_mono_ae
      (hAe.mono fun x hx h=>hCover x h hx)
    _ = _ := by rw [degree_gate_weighted_ranking (I:=I) ν hn hPosν S,hν]

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
