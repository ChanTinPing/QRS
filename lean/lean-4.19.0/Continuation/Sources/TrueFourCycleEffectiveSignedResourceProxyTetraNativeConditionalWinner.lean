module

public import TrueFourCycleEffectiveSignedResourceProxyTetraNativeWinnerIntegral
public import TrueFourCycleEffectiveSignedResourceProxyTetraMarkIndependentCondition
public import TrueFourCycleEffectiveSignedResourceProxyTetraTailClamp
@[expose] public section

namespace JSP960.TrueFourCycle
open Set MeasureTheory intervalIntegral Finset JSP960.BookPrivateCavity
open scoped Classical BigOperators
noncomputable section

def effectiveTetraSeedBox (J : Finset (Fin 3)) (τ : Fin 3→ℝ) : TetraPortKey→Set ℝ :=
  Sum.elim (fun i => if i∈J then Ioi (τ i) else univ) (fun _ => univ)

def effectiveTetraSealedLaw (μ : TetraPortKey→Measure ℝ) (J : Finset (Fin 3))
    (τ : Fin 3→ℝ) (e : TetraPortKey) : Measure ℝ :=
  let S := effectiveTetraSeedBox J τ e
  (μ e S)⁻¹ • (μ e).restrict S

theorem effective_tetra_sealed_exterior (μ : TetraPortKey→Measure ℝ)
    [∀ e,IsProbabilityMeasure (μ e)] (J : Finset (Fin 3)) (τ : Fin 3→ℝ) (i : Fin 3) :
    effectiveTetraSealedLaw μ J τ (.inr i)=μ (.inr i) := by
  simp [effectiveTetraSealedLaw,effectiveTetraSeedBox]

theorem effective_tetra_sealed_seed (μ : TetraPortKey→Measure ℝ)
    [∀ e,IsProbabilityMeasure (μ e)] (J : Finset (Fin 3)) (τ : Fin 3→ℝ) (i : Fin 3) :
    effectiveTetraSealedLaw μ J τ (.inl i)=
      if i∈J then effectiveTetraSeedCondition (μ (.inl i)) (τ i) else μ (.inl i) := by
  by_cases hi : i∈J <;> simp [effectiveTetraSealedLaw,effectiveTetraSeedBox,effectiveTetraSeedCondition,hi]

/-- On the actual nine-coordinate packed tape, conditioning the seed
seal first gives the true winner integral, with no clipping of the three
independent marks before that conditioning. -/
theorem effective_tetra_native_conditional_winner_zero
    (μ : TetraPortKey→Measure ℝ) [∀ i,IsProbabilityMeasure (μ i)]
    (J : Finset (Fin 3)) (h0 : (0:Fin 3)∈J) (τ : Fin 3→ℝ)
    (hτ : ∀ i,τ i∈Icc (0:ℝ) 1) (hp : ∀ i∈J,μ (.inl i) (Ioi (τ i))≠0)
    (hCont : ∀ e,ContinuousOn (offLifetimeTail (μ e)) (Icc 0 1)) :
    let M := Measure.pi (fun _ : Fin 3=>clockMeasure)
    let Ω := M.prod (Measure.pi μ)
    let E := (univ : Set (Fin 3→ℝ)) ×ˢ (Set.univ.pi (effectiveTetraSeedBox J τ))
    let ΩJ := (Ω E)⁻¹ • Ω.restrict E
    let P := effectiveTetraTailWindow (μ (.inr 0))
    let R := effectiveTetraTailWindow (effectiveTetraSealedLaw μ J τ (.inl 1))
    let W := effectiveTetraTailWindow (effectiveTetraSealedLaw μ J τ (.inl 2))
    ΩJ.real {w : (Fin 3→ℝ)×(TetraPortKey→ℝ) |
      winsGate tetraGreedyResources w.1 w.2 0 ∧ w.1 0<τ 0} =
    ∫ x in (0:ℝ)..τ 0,(offLifetimeTail (μ (.inr 1)) x*offLifetimeTail (μ (.inr 2)) x)*
      (1-effectiveProxyTetraRival1 P R x-effectiveProxyTetraRival1 P W x+
        effectiveProxyTetraRival2 P R W x) := by
  intro M Ω E ΩJ P R W
  letI : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
  let ν := effectiveTetraSealedLaw μ J τ
  have hA : ∀ e,μ e (effectiveTetraSeedBox J τ e) ≠ 0 := by
    rintro (e|e)
    · by_cases he : e∈J
      · simpa [effectiveTetraSeedBox,he] using hp e he
      · simp [effectiveTetraSeedBox,he]
    · simp [effectiveTetraSeedBox]
  haveI hν (e : TetraPortKey) : IsProbabilityMeasure (ν e) := by
    constructor
    simp only [ν,effectiveTetraSealedLaw,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply_univ]
    exact ENNReal.inv_mul_cancel (hA e) (measure_ne_top _ _)
  have hΛ : ΩJ=M.prod (Measure.pi ν) :=
    effective_life_box_leaves_marks_independent M μ (effectiveTetraSeedBox J τ) hA
  have hSeal0 : ∀ᵐ x ∂ν (.inl 0),τ 0<x := by
    rw [show ν (.inl 0)=effectiveTetraSeedCondition (μ (.inl 0)) (τ 0) by
      simp [ν,effective_tetra_sealed_seed,h0]]
    exact Measure.ae_smul_measure (ae_restrict_mem measurableSet_Ioi) _
  have hSeal : ∀ᵐ x ∂Measure.pi ν,τ 0<x (.inl 0) :=
    Measure.tendsto_eval_ae_ae (μ:=ν) (i:=.inl 0) hSeal0
  have hContν (i : Fin 3) : ContinuousOn (offLifetimeTail (ν (.inl i))) (Icc 0 1) := by
    by_cases hi : i∈J
    · simpa [ν,effective_tetra_sealed_seed,hi] using
        effective_tetra_seed_condition_tail_continuous (μ (.inl i)) (hτ i) (hCont (.inl i))
    · simpa [ν,effective_tetra_sealed_seed,hi] using hCont (.inl i)
  have hEq (i : Fin 3) : ν (.inr i)=μ (.inr i) := effective_tetra_sealed_exterior μ J τ i
  rw [hΛ]
  have H := effective_tetra_native_zero_win_integral ν (hτ 0) hSeal P R W
    (effective_tetra_tail_window_cont _ (hCont (.inr 0))) (effective_tetra_tail_window_cont _ (hContν 1))
    (effective_tetra_tail_window_cont _ (hContν 2))
    (by rw [hEq]; exact effective_tetra_tail_window_eq _) (effective_tetra_tail_window_eq _)
    (effective_tetra_tail_window_eq _)
  simpa only [hEq] using H

#print axioms effective_tetra_native_conditional_winner_zero
end
end JSP960.TrueFourCycle

