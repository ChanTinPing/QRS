module

public import TrueFourCycleEffectiveSignedResourceProxyPathNativeNeutralPair
@[expose] public section

namespace JSP960.TrueFourCycle
open Set MeasureTheory JSP960.BookPrivateCavity
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookSingleSurvival.Actual
open scoped Classical
noncomputable section

theorem effective_proxy_path_cut_zero_no_arrival (p : List EffectivePathStep)
    (h : ∀ f∈p,0≤f.mark) : normalizedEffectivePath p 0=true := by
  cases p with
  | nil => rfl
  | cons f fs =>
    have hf : ¬f.mark<0 := not_lt.mpr (h f (by simp))
    simp [normalizedEffectivePath,EffectivePathStep.eligible,hf]

theorem effective_proxy_right_zero_read {L : ℕ} (z : EffectiveProbeTape L)
    (hm : ∀ i,0≤z.1 i) (hEnd : 0<z.2 (.inl (Fin.last L))) :
    effectivePathRightRead 0 z=1 := by
  let p := SeparatedEffectivePath.ofProbeTape z
  have hP : ∀ f∈p.rightSteps,0≤f.mark := by
    intro f hf
    unfold SeparatedEffectivePath.rightSteps at hf
    obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hf
    exact hm i.rev
  change pathBoolWeight (effectivePathEndpoint (p.spokeDeaths (Fin.last L))
    p.rightSteps 0)=1
  have hp : 0<p.spokeDeaths (Fin.last L) := hEnd
  simp [effectivePathEndpoint,effective_proxy_path_cut_zero_no_arrival _ hP,hp,pathBoolWeight]

/-- The canonical order may put the logical neutral resource on the
opposite spoke, not the closure. In that branch the opposite spoke
is a.s. one and the entire active-pair covariance vanishes. -/
theorem effective_proxy_neutral_on_opposite_spoke_zero {L : ℕ}
    (ν : EffectivePathLifeKey L→Measure ℝ) [∀ i,IsProbabilityMeasure (ν i)]
    (hEnd : ν (.inl (Fin.last L)) (Ioi (0:ℝ))=1)
    (ρ : Measure ℝ) (s u : ℝ) :
    effectivePassiveConeMoment (fun _=>clockMeasure) ν ρ s 0 u=0 := by
  let : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
  let M := Measure.pi (fun _ : Fin L=>clockMeasure)
  let N := Measure.pi ν
  let P := M.prod N
  have hM : ∀ᵐ z ∂M,∀ j,0≤z j :=
    (iid_clock_coordinates_unit (I:=Fin L)).mono (fun _ h j=>(h j).1.le)
  have hN : ∀ᵐ z ∂N,0<z (.inl (Fin.last L)) :=
    Measure.tendsto_eval_ae_ae (μ:=ν) (i:=.inl (Fin.last L))
      ((ae_iff_measure_eq (measurableSet_Ioi.nullMeasurableSet)).mpr
        (by
          rw [measure_univ]
          change ν (.inl (Fin.last L)) (Ioi 0) = 1
          exact hEnd))
  have hA : ∀ᵐ z : EffectiveProbeTape L ∂P,effectivePathRightRead 0 z=1 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hM,Measure.quasiMeasurePreserving_snd.ae hN]
      with z hz hz'
    exact effective_proxy_right_zero_read z hz hz'
  have : IsProbabilityMeasure P := by
    unfold P M N
    infer_instance
  have hR : (∫ z,effectivePathRightRead 0 z ∂P)=1 := by
    rw [integral_congr_ae hA,integral_const]
    simp [Measure.real]
  have hPair :
      (∫ z,effectivePathLeftRead s z*effectivePathRightRead 0 z ∂P) =
        ∫ z,effectivePathLeftRead s z ∂P := by
    apply integral_congr_ae
    filter_upwards [hA] with z hz
    simp only [hz,mul_one]
  unfold effectivePassiveConeMoment
  dsimp only
  rw [←effective_finite_path_covariance_expansion s 0 (fun _ : Fin L=>clockMeasure) ν]
  change _*((∫ z,effectivePathLeftRead s z*effectivePathRightRead 0 z ∂P) -
    (∫ z,effectivePathLeftRead s z ∂P)*(∫ z,effectivePathRightRead 0 z ∂P))=0
  rw [hPair,hR,mul_one,sub_self,mul_zero]

#print axioms effective_proxy_neutral_on_opposite_spoke_zero
end
end JSP960.TrueFourCycle
