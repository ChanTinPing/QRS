module

-- Unverified source: marked effective cone continuity, all three horizons.
public import TrueFourCycleNativeMarkedHorizonStability
public import TrueFourCycleNativePortLifeNoAtom
public import TrueFourCycleNativeEffectiveCanonicalTime
@[expose] public section

/-! Native finite cones under the heterogeneous product lifetime law.
The only atoms excluded are exact queried horizons. There is no
assumption that all ports are identically distributed or atomless as
complete measures. -/
namespace JSP960.TrueFourCycle
open JSP960.BookPrivateCavity JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.IntegerCut JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open MeasureTheory Set Filter
open scoped Topology
noncomputable section

private theorem native_cone_ae_eval_ne_of_null {I : Type*} [Fintype I]
    (ν : I→Measure ℝ) [∀ i,IsProbabilityMeasure (ν i)] (i : I) (t : ℝ)
    (h : (ν i) ({t}:Set ℝ) = 0) :
    ∀ᵐ x ∂Measure.pi ν,x i ≠ t := by
  rw [ae_iff]
  simp only [not_not]
  change (Measure.pi ν) (Function.eval i ⁻¹' ({t}:Set ℝ)) = 0
  exact Measure.pi_eval_preimage_null ν h

theorem native_effective_passive_cone_continuousAt {L : ℕ}
    (μ : Fin L→Measure ℝ) [∀ i,IsProbabilityMeasure (μ i)]
    (ν : EffectivePathLifeKey L→Measure ℝ) [∀ i,IsProbabilityMeasure (ν i)]
    (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (t : Fin 3→ℝ)
    (hM₀ : ∀ i,μ i ({t 0}:Set ℝ)=0) (hM₁ : ∀ i,μ i ({t 1}:Set ℝ)=0)
    (hD₀ : ν (.inl 0) ({t 0}:Set ℝ)=0)
    (hD₁ : ν (.inl (Fin.last L)) ({t 1}:Set ℝ)=0)
    (hH : ρ ({t 2}:Set ℝ)=0) :
    ContinuousAt (fun s=>effectivePassiveConeMoment μ ν ρ (s 0) (s 1) (s 2)) t := by
  let Q : Measure (EffectiveProbeTape L) := (Measure.pi μ).prod (Measure.pi ν)
  let : IsProbabilityMeasure Q := by unfold Q; infer_instance
  let F (s : Fin 3→ℝ) (z : EffectiveProbeTape L) := effectivePathLeftRead (s 0) z
  let G (s : Fin 3→ℝ) (z : EffectiveProbeTape L) := effectivePathRightRead (s 1) z
  let H (s : Fin 3→ℝ) (z : ℝ) := pathBoolWeight (decide (s 2<z))
  have hfM (s : Fin 3→ℝ) : Measurable (F s) := effective_left_read_measurable (s 0)
  have hgM (s : Fin 3→ℝ) : Measurable (G s) := effective_right_read_measurable (s 1)
  have hhM (s : Fin 3→ℝ) : Measurable (H s) := effective_passive_alive_measurable (s 2)
  have hBit (b : Bool) : |pathBoolWeight b|≤1 := by cases b <;> norm_num [pathBoolWeight]
  have hfB (s : Fin 3→ℝ) (z : EffectiveProbeTape L) : |F s z|≤1 := hBit _
  have hgB (s : Fin 3→ℝ) (z : EffectiveProbeTape L) : |G s z|≤1 := hBit _
  have hhB (s : Fin 3→ℝ) (z : ℝ) : |H s z|≤1 := hBit _
  have hMark (a : ℝ) (ha : ∀ i,μ i ({a}:Set ℝ)=0) :
      ∀ᵐ z ∂Q,∀ i,z.1 i≠a := by
    have h : ∀ᵐ z ∂Measure.pi μ,∀ i,z i≠a := by
      rw [ae_all_iff]
      intro i
      exact native_cone_ae_eval_ne_of_null μ i a (ha i)
    exact (Measure.quasiMeasurePreserving_fst (μ:=Measure.pi μ) (ν:=Measure.pi ν)).ae h
  have hLife (e : EffectivePathLifeKey L) (a : ℝ) (ha : ν e ({a}:Set ℝ)=0) :
      ∀ᵐ z ∂Q,z.2 e≠a :=
    (Measure.quasiMeasurePreserving_snd (μ:=Measure.pi μ) (ν:=Measure.pi ν)).ae
      (native_cone_ae_eval_ne_of_null ν e a ha)
  have hfA : ∀ᵐ z ∂Q,∀ᶠ s in 𝓝 t,F s z=F t z := by
    filter_upwards [hMark (t 0) hM₀,hLife (.inl 0) (t 0) hD₀] with z hm hd
    let P := SeparatedEffectivePath.ofProbeTape z
    have hSteps : ∀ a∈P.leftSteps,a.mark≠t 0 := by
      intro a ha
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
      exact hm i
    have ht := native_marked_path_endpoint_locally_constant (P.spokeDeaths 0) (t 0) P.leftSteps hd hSteps
    have hComp := ((continuous_apply (0:Fin 3)).continuousAt :
       ContinuousAt (fun s : Fin 3→ℝ=>s 0) t).eventually ht
    filter_upwards [hComp] with s hs
    exact congrArg pathBoolWeight hs
  have hgA : ∀ᵐ z ∂Q,∀ᶠ s in 𝓝 t,G s z=G t z := by
    filter_upwards [hMark (t 1) hM₁,hLife (.inl (Fin.last L)) (t 1) hD₁] with z hm hd
    let P := SeparatedEffectivePath.ofProbeTape z
    have hSteps : ∀ a∈P.rightSteps,a.mark≠t 1 := by
      intro a ha
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
      exact hm i.rev
    have ht := native_marked_path_endpoint_locally_constant (P.spokeDeaths (Fin.last L)) (t 1) P.rightSteps hd hSteps
    have hComp := ((continuous_apply (1:Fin 3)).continuousAt :
       ContinuousAt (fun s : Fin 3→ℝ=>s 1) t).eventually ht
    filter_upwards [hComp] with s hs
    exact congrArg pathBoolWeight hs
  have hhA : ∀ᵐ z ∂ρ,∀ᶠ s in 𝓝 t,H s z=H t z := by
    have hn : ∀ᵐ z ∂ρ,z≠t 2 := ae_iff.mpr (by simpa only [not_not] using! hH)
    filter_upwards [hn] with z hz
    have hComp := ((continuous_apply (2:Fin 3)).continuousAt :
       ContinuousAt (fun s : Fin 3→ℝ=>s 2) t).eventually
        (native_marked_deterministic_threshold_locally_constant z (t 2) hz)
    filter_upwards [hComp] with s hs
    unfold H
    exact congrArg pathBoolWeight (Bool.decide_congr hs.2)
  have hFC := native_marked_integral_continuousAt_of_local_agreement Q F t hfM 1 hfB hfA
  have hGC := native_marked_integral_continuousAt_of_local_agreement Q G t hgM 1 hgB hgA
  have hHC := native_marked_integral_continuousAt_of_local_agreement ρ H t hhM 1 hhB hhA
  have hFG : ContinuousAt (fun s=>∫ z,F s z*G s z ∂Q) t := by
    apply native_marked_integral_continuousAt_of_local_agreement Q (fun s z => F s z * G s z) t
      (fun s=>(hfM s).mul (hgM s)) 1
    · intro s z
      rw [abs_mul]
      exact (mul_le_mul (hfB s z) (hgB s z) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    · filter_upwards [hfA,hgA] with z hf hg
      filter_upwards [hf,hg] with s hfs hgs
      rw [hfs,hgs]
  have hEq : (fun s=>effectivePassiveConeMoment μ ν ρ (s 0) (s 1) (s 2)) =
      fun s=>(∫ z,H s z ∂ρ)*((∫ z,F s z*G s z ∂Q)-(∫ z,F s z ∂Q)*(∫ z,G s z ∂Q)) := by
    funext s
    unfold effectivePassiveConeMoment
    exact congrArg (fun R : ℝ=>(∫ z,H s z ∂ρ)*R)
      (effective_finite_path_covariance_expansion (s 0) (s 1) μ ν).symm
  rw [hEq]
  exact hHC.mul (hFG.sub (hFC.mul hGC))

namespace NativeConeCfg

variable {Root : Type*} {g : Graph} {os : List Offer} {B q n row L v : ℕ}
variable {xs : Fin (L+1)↪ℕ} {ban : Finset Offer} {κ : ℝ}

theorem continuousAt_scoreAt_below_two
    (y : NativeConeCfg (Root:=Root) (g:=g) (os:=os) (B:=B) (q:=q) (n:=n)
      (row:=row) (v:=v) (xs:=xs) (ban:=ban) (κ:=κ))
    (t : Fin 3→ℝ) (ht : ∀ i,t i<2) :
    ContinuousAt (effectiveScoreAt y) t := by
  let : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
  unfold effectiveScoreAt
  by_cases hL : q<4*L
  · simpa only [ite_eq_left hL] using (continuousAt_const : ContinuousAt (fun _ : Fin 3→ℝ => (0:ℝ)) t)
  · simp only [ite_eq_right hL]
    apply native_effective_passive_cone_continuousAt
    · intro i
      simp [clockMeasure]
    · intro i
      simp [clockMeasure]
    · exact native_effective_port_life_no_atom_below_two _ _ _ (ht 0)
    · exact native_effective_port_life_no_atom_below_two _ _ _ (ht 1)
    · exact native_effective_port_life_no_atom_below_two _ _ _ (ht 2)

end NativeConeCfg

theorem eventually_native_canonical_effective_cone_time_continuousAt :
    ∀ᶠ n : ℕ in atTop,∀ (T : Offer) (L v : ℕ) (xs : Fin (L+1)↪ℕ)
      (roots : Fin 3→{e // e∈faceEdges T})
      (h : PrefixTrace (lowerCommonSteps n)) (t : Fin 3→ℝ), (∀ i,t i<2) →
      ContinuousAt (fun s : Fin 3→ℝ=>nativeConeCanonicalEffectiveCell n T v xs roots s h) t := by
  classical
  filter_upwards [eventually_canonical_native_long_ordinary_cfg_is_actual,
    eventually_canonical_native_C4_handoff] with n hO hH
  intro T L v xs roots h t ht
  let g := physicalCompleteGraph n
  let G := host g h
  let good := traceGood (nativeC4Strong n) 0 g h ∧ Eligible G T ∧
    (OwnedMarkedCore.cone v L xs).valid T G (roots 0).val
  by_cases hGood : good
  · have hEnd : nativeC4Strong n (lowerCommonSteps n) G := by
      simpa only [zero_add] using native_c4_trace_endpoint (nativeC4Strong n) h hGood.1
    have hHost : NativeTerminalEndpoint n nativeC4CutA (physicalCompleteOffers n) G :=
      (hH _ hEnd.1.1.1 hEnd.1.2 (native_c4_wheels_restrict hEnd.1.1.2)).1
    obtain ⟨hL,hv,_,hT,hI,_,_⟩ := hGood.2.2
    obtain ⟨y₀,_,_⟩ := hO T L v xs (fun _=>0) h hL hv hHost hT hI
    let τ (s : Fin 3→ℝ) := nativeConeCanonicalHorizons roots s v xs
    have hTf (s : Fin 3→ℝ) : nativeConeCanonicalEffectiveCell n T v xs roots s h =
        NativeConeCfg.effectiveScoreAt y₀ (τ s) := by
      obtain ⟨y,hy,hs⟩ := hO T L v xs (τ s) h hL hv hHost hT hI
      unfold nativeConeCanonicalEffectiveCell
      dsimp only
      rw [ite_eq_left hGood,hy]
      change NativeConeCfg.effectiveScoreAt y y.t=NativeConeCfg.effectiveScoreAt y₀ _
      rw [hs]
      exact NativeConeCfg.scoreAt_eq_of_same_ports y y₀ _
    have hτ : Continuous τ := continuous_pi (fun j=>
      continuous_apply (nativeConeComparisonOrder (fun i=>(roots i).val) v xs j))
    have hτt : ∀ j,τ t j<2 := fun j=>ht _
    simp_rw [hTf]
    exact (NativeConeCfg.continuousAt_scoreAt_below_two y₀ (τ t) hτt).comp hτ.continuousAt
  · have hZero (s : Fin 3→ℝ) : nativeConeCanonicalEffectiveCell n T v xs roots s h=0 := by
      unfold nativeConeCanonicalEffectiveCell
      dsimp only
      rw [ite_eq_right hGood]
    simp_rw [hZero]
    exact continuousAt_const

#print axioms eventually_native_canonical_effective_cone_time_continuousAt
end
end JSP960.TrueFourCycle
