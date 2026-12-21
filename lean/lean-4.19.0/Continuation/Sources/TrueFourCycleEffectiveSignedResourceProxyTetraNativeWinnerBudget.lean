module

public import TrueFourCycleEffectiveSignedResourceProxyTetraNativeConditionalWinner
public import TrueFourCycleEffectiveSignedResourceProxyTetraExactWinner
@[expose] public section

namespace JSP960.TrueFourCycle
open Set MeasureTheory intervalIntegral Finset JSP960.BookPrivateCavity
open scoped Classical BigOperators
noncomputable section

theorem effective_tetra_tail_probability (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (s : ℝ) : offLifetimeTail μ s∈Icc (0:ℝ) 1 := by
  refine ⟨ENNReal.toReal_nonneg,?_⟩
  have h : μ (Ioi s)≤1 := (measure_mono (subset_univ _)).trans_eq (by simp)
  exact (ENNReal.toReal_mono (by simp) h).trans_eq ENNReal.toReal_one

theorem effective_tetra_tail_antitone (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Antitone (offLifetimeTail μ) :=
  fun _ _ h=>ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Ioi_subset_Ioi h))

/-- Quantitative focal-winning mass for the actual heterogeneous packed
tetrahedron. The estimate is the same for each subset of sealed seeds
that contains the focal seed; rival seeds may be sealed or unsealed. -/
theorem effective_tetra_native_conditional_winner_budget
    (μ : TetraPortKey→Measure ℝ) [∀ i,IsProbabilityMeasure (μ i)]
    (J : Finset (Fin 3)) (h0 : (0:Fin 3)∈J) (τ : Fin 3→ℝ)
    (hτ : ∀ i,τ i∈Icc (0:ℝ) 1) (hp : ∀ i∈J,μ (.inl i) (Ioi (τ i))≠0)
    (hCont : ∀ e,ContinuousOn (offLifetimeTail (μ e)) (Icc 0 1))
    {D u : ℝ} (hD : 0<D) (hu : 0≤u) (ht : effectiveLinkPhysicalTime D u=τ 0)
    (hQ : ∀ (i : Fin 3),∀ s∈Icc (0:ℝ) 1,
      offLifetimeTail (μ (.inr i)) s≤2*effectiveProxySafeProfile D s) :
    let M := Measure.pi (fun _ : Fin 3=>clockMeasure)
    let Ω := M.prod (Measure.pi μ)
    let E := (univ : Set (Fin 3→ℝ)) ×ˢ (Set.univ.pi (effectiveTetraSeedBox J τ))
    let ΩJ := (Ω E)⁻¹ • Ω.restrict E
    let w := ΩJ.real {z : (Fin 3→ℝ)×(TetraPortKey→ℝ) |
      winsGate tetraGreedyResources z.1 z.2 0 ∧ z.1 0<τ 0}
    let b := ∫ s in (0:ℝ)..τ 0,
      offLifetimeTail (μ (.inr 1)) s*offLifetimeTail (μ (.inr 2)) s
    b≤4*u/D ∧ 0≤w ∧ w≤b ∧ |w-b|≤16*Real.exp u/D^2 := by
  intro M Ω E ΩJ w b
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
  have hContν (i : Fin 3) : ContinuousOn (offLifetimeTail (ν (.inl i))) (Icc 0 1) := by
    by_cases hi : i∈J
    · simpa [ν,effective_tetra_sealed_seed,hi] using
        effective_tetra_seed_condition_tail_continuous (μ (.inl i)) (hτ i) (hCont (.inl i))
    · simpa [ν,effective_tetra_sealed_seed,hi] using hCont (.inl i)
  let P := effectiveTetraTailWindow (μ (.inr 0))
  let R := effectiveTetraTailWindow (ν (.inl 1))
  let W := effectiveTetraTailWindow (ν (.inl 2))
  let A (s : ℝ) := effectiveTetraTailWindow (μ (.inr 1)) s *
    effectiveTetraTailWindow (μ (.inr 2)) s
  have hwin : w =
      ∫ x in (0:ℝ)..τ 0,A x*(1-effectiveProxyTetraRival1 P R x-effectiveProxyTetraRival1 P W x+
        effectiveProxyTetraRival2 P R W x) := by
    dsimp only [w]
    rw [effective_tetra_native_conditional_winner_zero μ J h0 τ hτ hp hCont]
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le (hτ 0).1] at hs
    have hs' : s∈Icc (0:ℝ) 1 := ⟨hs.1,hs.2.trans (hτ 0).2⟩
    simp only [A,effective_tetra_tail_window_eq _ hs']
    rfl
  have hbare : b=∫ x in (0:ℝ)..τ 0,A x := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le (hτ 0).1] at hs
    simp only [A,effective_tetra_tail_window_eq _ ⟨hs.1,hs.2.trans (hτ 0).2⟩]
  have hT : effectiveLinkPhysicalTime D u≤1 := ht.le.trans (hτ 0).2
  have hSub : Icc 0 (effectiveLinkPhysicalTime D u)⊆Icc 0 1 :=
    fun _ hs=>⟨hs.1,hs.2.trans hT⟩
  have hA' (s : ℝ) (hs : s∈Icc 0 (effectiveLinkPhysicalTime D u)) :
      0≤A s ∧ A s≤4*effectiveProxySafeProfile D s^2 := by
    have hs' := hSub hs
    simp only [A,effective_tetra_tail_window_eq _ hs']
    refine ⟨by unfold offLifetimeTail; positivity,?_⟩
    exact (mul_le_mul (hQ 1 s hs') (hQ 2 s hs') ENNReal.toReal_nonneg
      ((effective_tetra_tail_probability (μ (.inr 1)) s).1.trans (hQ 1 s hs'))).trans_eq (by ring)
  have hPq (s : ℝ) (hs : s∈Icc 0 (effectiveLinkPhysicalTime D u)) :
      P s≤2*effectiveProxySafeProfile D s := by simpa only [P,effective_tetra_tail_window_eq _ (hSub hs)] using hQ 0 s (hSub hs)
  have hPB (s : ℝ) (hs : s∈Icc 0 (effectiveLinkPhysicalTime D u)) : P s∈Icc (0:ℝ) 1 := by
    simpa only [P,effective_tetra_tail_window_eq _ (hSub hs)] using effective_tetra_tail_probability (μ (.inr 0)) s
  have hRB (s : ℝ) (hs : s∈Icc 0 (effectiveLinkPhysicalTime D u)) : R s∈Icc (0:ℝ) 1 := by
    simpa only [R,effective_tetra_tail_window_eq _ (hSub hs)] using effective_tetra_tail_probability (ν (.inl 1)) s
  have hWB (s : ℝ) (hs : s∈Icc 0 (effectiveLinkPhysicalTime D u)) : W s∈Icc (0:ℝ) 1 := by
    simpa only [W,effective_tetra_tail_window_eq _ (hSub hs)] using effective_tetra_tail_probability (ν (.inl 2)) s
  have hPmon : AntitoneOn P (Icc 0 (effectiveLinkPhysicalTime D u)) := by
    intro s hs t ht' hst
    simpa only [P,effective_tetra_tail_window_eq _ (hSub hs),effective_tetra_tail_window_eq _ (hSub ht')] using
      effective_tetra_tail_antitone (μ (.inr 0)) hst
  rw [hwin,hbare,←ht]
  exact effective_proxy_tetra_exact_winner hD hu hT A P R W
    ((effective_tetra_tail_window_cont _ (hCont (.inr 1))).mul
      (effective_tetra_tail_window_cont _ (hCont (.inr 2))))
    (effective_tetra_tail_window_cont _ (hCont (.inr 0)))
    (effective_tetra_tail_window_cont _ (hContν 1)) (effective_tetra_tail_window_cont _ (hContν 2))
    hA' hPB hPq hRB hWB hPmon

#print axioms effective_tetra_native_conditional_winner_budget
end
end JSP960.TrueFourCycle

