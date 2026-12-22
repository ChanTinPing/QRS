module

public import TrueFourCycleEffectiveSignedResourceProxyTetraNativeRoleCondition
public import TrueFourCycleEffectiveSignedResourceProxyTetraNativeWinnerBudget
@[expose] public section

namespace JSP960.TrueFourCycle
open Set MeasureTheory intervalIntegral Finset JSP960.BookPrivateCavity
open scoped Classical BigOperators
noncomputable section

def effectiveTetraNativeBare (μ : TetraPortKey→Measure ℝ) (τ : Fin 3→ℝ) (i : Fin 3) : ℝ :=
  let p := Equiv.swap 0 i
  ∫ s in (0:ℝ)..τ i,
    offLifetimeTail (μ (.inr (p 1))) s*offLifetimeTail (μ (.inr (p 2))) s

def effectiveTetraNativeSealedWinningMass (μ : TetraPortKey→Measure ℝ)
    (τ : Fin 3→ℝ) (J : Finset (Fin 3)) (i : Fin 3) : ℝ :=
  let M := Measure.pi (fun _ : Fin 3=>clockMeasure)
  let Ω := M.prod (Measure.pi μ)
  let E := (univ : Set (Fin 3→ℝ)) ×ˢ (Set.univ.pi (effectiveTetraSeedBox J τ))
  let ΩJ := (Ω E)⁻¹ • Ω.restrict E
  ΩJ.real (effectiveTetraNativeWinnerEvent τ i)

/-- A physical focal gate can occupy any of the three actual roles.
The bare reference depends on its own horizon only, never on the set
of sealed seeds, which is the cancellation used in the half-braces. -/
theorem effective_tetra_native_any_winner_budget
    (μ : TetraPortKey→Measure ℝ) [∀ i,IsProbabilityMeasure (μ i)]
    (J : Finset (Fin 3)) {i : Fin 3} (hi : i∈J) (τ : Fin 3→ℝ)
    (hτ : ∀ j,τ j∈Icc (0:ℝ) 1) (hp : ∀ j∈J,μ (.inl j) (Ioi (τ j))≠0)
    (hCont : ∀ e,ContinuousOn (offLifetimeTail (μ e)) (Icc 0 1))
    {D u : ℝ} (hD : 0<D) (hu : 0≤u) (ht : effectiveLinkPhysicalTime D u=τ i)
    (hQ : ∀ (j : Fin 3),∀ s∈Icc (0:ℝ) 1,
      offLifetimeTail (μ (.inr j)) s≤2*effectiveProxySafeProfile D s) :
    let w := effectiveTetraNativeSealedWinningMass μ τ J i
    let b := effectiveTetraNativeBare μ τ i
    b≤4*u/D ∧ 0≤w ∧ w≤b ∧ |w-b|≤16*Real.exp u/D^2 := by
  intro w b
  let p := Equiv.swap (0:Fin 3) i
  let μ' := fun e=>μ (effectiveTetraPermute p e)
  let J' := J.map p.symm.toEmbedding
  let τ' := τ ∘ p
  have h0 : p 0=i := Equiv.swap_apply_left _ _
  have h0J : (0:Fin 3)∈J' := by
    exact Finset.mem_map.mpr ⟨i,hi,by simp [p]⟩
  have hp' : ∀ j∈J',μ' (.inl j) (Ioi (τ' j))≠0 := by
    intro j hj
    obtain ⟨k,hk,rfl⟩ := Finset.mem_map.mp hj
    simpa [μ',effectiveTetraPermute,τ'] using hp k hk
  have ht' : effectiveLinkPhysicalTime D u=τ' 0 := by simpa only [τ',Function.comp_apply,h0] using ht
  have H := effective_tetra_native_conditional_winner_budget μ' J' h0J τ'
    (fun j=>hτ (p j)) hp' (fun e=>hCont _) hD hu ht' (fun j=>hQ (p j))
  have hE : w=effectiveTetraNativeSealedWinningMass μ' τ' J' 0 := by
    have h := effective_tetra_native_conditional_role_eq μ p J τ 0
    simpa only [effectiveTetraNativeSealedWinningMass,w,h0] using h
  rw [hE]
  simpa only [b,effectiveTetraNativeBare,effectiveTetraNativeSealedWinningMass,effectiveTetraNativeWinnerEvent,
    μ',effectiveTetraPermute,Equiv.sumCongr_apply,Sum.map_inr,τ',Function.comp_apply,p,Equiv.swap_apply_left] using H

#print axioms effective_tetra_native_any_winner_budget
end
end JSP960.TrueFourCycle

