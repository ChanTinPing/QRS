module

-- Unverified source: continuity of the physical packed tetra source.
public import TrueFourCycleNativeMarkedHorizonStability
public import TrueFourCycleNativePortLifeNoAtom
public import TrueFourCycleNativeEffectiveTetraTime
@[expose] public section

/-! The winner selection uses only the original marks and lifetimes,
not the requested readout horizons. Both joint and marginal readout
means vary continuously at the actual allowed horizons. -/
namespace JSP960.TrueFourCycle
open JSP960.BookPrivateCavity JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open MeasureTheory Set Filter
open scoped Topology
noncomputable section
local instance (P : Prop) : Decidable P := Classical.propDecidable P

private theorem native_tetra_ae_eval_ne_of_null {I : Type*} [Fintype I]
    (ν : I→Measure ℝ) [∀ i,IsProbabilityMeasure (ν i)] (i : I) (t : ℝ)
    (h : (ν i) ({t}:Set ℝ) = 0) :
    ∀ᵐ x ∂Measure.pi ν,x i ≠ t := by
  rw [ae_iff]
  simp only [not_not]
  change (Measure.pi ν) (Function.eval i ⁻¹' ({t}:Set ℝ)) = 0
  exact Measure.pi_eval_preimage_null ν h

theorem native_packed_tetra_moment_continuousAt
    (μ : Fin 3→Measure ℝ) [∀ i,IsProbabilityMeasure (μ i)]
    (ν : TetraPortKey→Measure ℝ) [∀ i,IsProbabilityMeasure (ν i)]
    (j : Fin 3→Fin 3) (t : Fin 3→ℝ)
    (hM : ∀ i,μ (j i) ({t i}:Set ℝ)=0)
    (hL : ∀ i,ν (.inl (j i)) ({t i}:Set ℝ)=0) :
    ContinuousAt (tetraPackedActivePassive ((Measure.pi μ).prod (Measure.pi ν)) j) t := by
  let D : Measure TetraGreedyTape := (Measure.pi μ).prod (Measure.pi ν)
  let : IsProbabilityMeasure D := by unfold D; infer_instance
  let F (i : Fin 3) (s : Fin 3→ℝ) (z : TetraGreedyTape) :=
    packedTetraRead z.1 z.2 (j i) (s i)
  have hMeas (i : Fin 3) (s : Fin 3→ℝ) : Measurable (F i s) := by
    have h := (packed_tetra_variable_read_measurable (j i)
      (fun _ : Unit=>s i) measurable_const).comp
      (measurable_const.prodMk measurable_id : Measurable (fun z : TetraGreedyTape=>((),z)))
    exact h
  have hB (i : Fin 3) (s : Fin 3→ℝ) (z : TetraGreedyTape) : |F i s z| ≤ 1 := by
    unfold F packedTetraRead pathBoolWeight
    split <;> norm_num
  have hEvent (i : Fin 3) :
      ∀ᵐ z ∂D, ∀ᶠ s in 𝓝 t, F i s z=F i t z := by
    have hm₀ := native_tetra_ae_eval_ne_of_null μ (j i) (t i) (hM i)
    have hd₀ := native_tetra_ae_eval_ne_of_null ν (.inl (j i)) (t i) (hL i)
    have hm : ∀ᵐ z ∂D, z.1 (j i) ≠ t i :=
      (Measure.quasiMeasurePreserving_fst (μ:=Measure.pi μ) (ν:=Measure.pi ν)).ae hm₀
    have hd : ∀ᵐ z ∂D, z.2 (.inl (j i)) ≠ t i :=
      (Measure.quasiMeasurePreserving_snd (μ:=Measure.pi μ) (ν:=Measure.pi ν)).ae hd₀
    filter_upwards [hm,hd] with z hzM hzD
    exact ((continuous_apply i).continuousAt : ContinuousAt (fun s : Fin 3→ℝ=>s i) t).eventually
      (native_marked_tetra_bit_locally_constant z.1 z.2 (j i) (t i) hzM hzD)
  have h0 : ContinuousAt (fun s=>∫ z,F 0 s z ∂D) t :=
    native_marked_integral_continuousAt_of_local_agreement D _ t (hMeas 0) 1 (hB 0) (hEvent 0)
  have h12 : ContinuousAt (fun s=>∫ z,F 1 s z*F 2 s z ∂D) t := by
    apply native_marked_integral_continuousAt_of_local_agreement D (fun s z => F 1 s z * F 2 s z) t
      (fun s=>(hMeas 1 s).mul (hMeas 2 s)) 1
    · intro s z
      rw [abs_mul]
      exact (mul_le_mul (hB 1 s z) (hB 2 s z) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    · filter_upwards [hEvent 1,hEvent 2] with z h₁ h₂
      filter_upwards [h₁,h₂] with s hs₁ hs₂
      rw [hs₁,hs₂]
  have h012 : ContinuousAt (fun s=>∫ z,F 0 s z*(F 1 s z*F 2 s z) ∂D) t := by
    apply native_marked_integral_continuousAt_of_local_agreement D
      (fun s z => F 0 s z * (F 1 s z * F 2 s z)) t
      (fun s=>(hMeas 0 s).mul ((hMeas 1 s).mul (hMeas 2 s))) 1
    · intro s z
      simp only [abs_mul]
      have h' := (mul_le_mul (hB 1 s z) (hB 2 s z) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      exact (mul_le_mul (hB 0 s z) h' (by positivity) zero_le_one).trans_eq (one_mul _)
    · filter_upwards [hEvent 0,hEvent 1,hEvent 2] with z h₀ h₁ h₂
      filter_upwards [h₀,h₁,h₂] with s hs₀ hs₁ hs₂
      rw [hs₀,hs₁,hs₂]
  exact h012.sub (h0.mul h12)

theorem native_tetra_canonical_time_continuousAt_below_two (n : ℕ) (T : Offer) (z : ℕ)
    (roots : Fin 3→{e // e∈faceEdges T}) (hi : Function.Injective roots)
    (h : PrefixTrace (lowerCommonSteps n)) (t : Fin 3→ℝ) (ht : ∀ i,t i<2) :
    ContinuousAt (fun s=>nativeTetraCanonicalEffectiveCell n T z roots hi s h) t := by
  classical
  unfold nativeTetraCanonicalEffectiveCell
  dsimp only
  split
  · split
    · let : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
      apply native_packed_tetra_moment_continuousAt
      · intro i
        simp [clockMeasure]
      · intro i
        exact native_effective_port_life_no_atom_below_two _ _ _ (ht i)
    · exact continuousAt_const
  · exact continuousAt_const

#print axioms native_tetra_canonical_time_continuousAt_below_two
end
end JSP960.TrueFourCycle
