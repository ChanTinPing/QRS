module

public import TrueFourCycleEffectiveSignedResourceProxyTetraNativeReadMoments
public import TrueFourCycleEffectiveSignedResourceProxyTetraNativeAnyWinner
public import TrueFourCycleEffectiveSignedResourceProxyTetraWinnerSharp
@[expose] public section

namespace JSP960.TrueFourCycle
open Set MeasureTheory intervalIntegral Finset JSP960.BookPrivateCavity
open scoped Classical BigOperators
noncomputable section

def effectiveTetraPackedLaw (μ : TetraPortKey→Measure ℝ) : Measure EffectiveProxyPackedTetra :=
  (Measure.pi (fun _ : Fin 3=>clockMeasure)).prod (Measure.pi μ)

def effectiveTetraNativeMoment (μ : TetraPortKey→Measure ℝ) (τ : Fin 3→ℝ)
    (J : Finset (Fin 3)) : ℝ :=
  ∫ z,∏ i∈J,packedTetraRead z.1 z.2 i (τ i) ∂effectiveTetraPackedLaw μ

theorem effective_tetra_native_moment_recast (μ : TetraPortKey→Measure ℝ) [∀ i,IsProbabilityMeasure (μ i)]
    (J : Finset (Fin 3)) (τ : Fin 3→ℝ) (hp : ∀ i∈J,μ (.inl i) (Ioi (τ i))≠0) :
    effectiveTetraNativeMoment μ τ J =
      (∏ i∈J,offLifetimeTail (μ (.inl i)) (τ i))*
      (1-∑ i∈J,effectiveTetraNativeSealedWinningMass μ τ J i) :=
  effective_tetra_native_read_moment μ J τ hp

set_option maxHeartbeats 5000000 in
/-- The previously conditional scalar half-brace estimate now applies
to the actual native packed nine-coordinate law. No conditional winning
masses nor independence of rival faces appear as theorem hypotheses. -/
theorem effective_tetra_native_packed_half_brace_phase (μ : TetraPortKey→Measure ℝ)
    [∀ i,IsProbabilityMeasure (μ i)] {D u v : ℝ}
    (hD : 0<D) (hu : 0≤u) (hv : 0≤v) (hvu : v≤u)
    (ht : effectiveLinkPhysicalTime D u∈Icc (0:ℝ) 1)
    (hs : effectiveLinkPhysicalTime D v∈Icc (0:ℝ) 1)
    (hCont : ∀ e,ContinuousOn (offLifetimeTail (μ e)) (Icc 0 1))
    (hQ : ∀ e,∀ s∈Icc (0:ℝ) 1,
      0<offLifetimeTail (μ e) s ∧ offLifetimeTail (μ e) s≤2*effectiveProxySafeProfile D s) :
    let τ : Fin 3→ℝ := ![effectiveLinkPhysicalTime D u,effectiveLinkPhysicalTime D v,effectiveLinkPhysicalTime D v]
    let E := effectiveTetraNativeMoment μ τ
    |E {0,1,2}-E {0}*E {1,2}|≤(1792/D^2)*Real.exp (-u)*(Real.exp (-v))^2*Real.exp u ∧
    |E {1,2}-E {1}*E {2}|≤(512/D^2)*Real.exp (-v) := by
  intro τ E
  let Z (J : Finset (Fin 3)) (i : Fin 3) := effectiveTetraNativeSealedWinningMass μ τ J i
  let b (i : Fin 3) := effectiveTetraNativeBare μ τ i
  let a (i : Fin 3) := offLifetimeTail (μ (.inl i)) (τ i)
  have hτ (i : Fin 3) : τ i∈Icc (0:ℝ) 1 := by fin_cases i <;> first | exact ht | exact hs
  have hp (J : Finset (Fin 3)) (i : Fin 3) (_ : i∈J) : μ (.inl i) (Ioi (τ i))≠0 := by
    intro h
    have H := (hQ (.inl i) _ (hτ i)).1
    rw [offLifetimeTail,h,ENNReal.toReal_zero] at H
    exact (lt_irrefl _ H)
  have hW (J : Finset (Fin 3)) (i : Fin 3) (hi : i∈J)
      (z : ℝ) (hz : 0≤z) (hE : effectiveLinkPhysicalTime D z=τ i) :
      b i≤4*z/D ∧ 0≤Z J i ∧ Z J i≤b i ∧ |Z J i-b i|≤16*Real.exp z/D^2 :=
    effective_tetra_native_any_winner_budget μ J hi τ hτ (hp J) hCont hD hz hE
      (fun j s hs'=>(hQ (.inr j) s hs').2)
  have hZ₀ := hW {0} 0 (by decide) u hu rfl
  have hZ₁ := hW {1} 1 (by decide) v hv rfl
  have hZ₂ := hW {2} 2 (by decide) v hv rfl
  have hP₁ := hW {1,2} 1 (by decide) v hv rfl
  have hP₂ := hW {1,2} 2 (by decide) v hv rfl
  have hB₀ := hW {0,1,2} 0 (by decide) u hu rfl
  have hB₁ := hW {0,1,2} 1 (by decide) v hv rfl
  have hB₂ := hW {0,1,2} 2 (by decide) v hv rfl
  have hUE : 16*Real.exp v/D^2≤16*Real.exp u/D^2 :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hvu) (by norm_num)) (by positivity)
  have hA (i : Fin 3) (z : ℝ) (hz : 0≤z) (hi : effectiveLinkPhysicalTime D z=τ i) :
      0≤a i ∧ a i≤2*Real.exp (-z) := by
    have H := hQ (.inl i) (τ i) (hτ i)
    refine ⟨H.1.le,H.2.trans_eq ?_⟩
    rw [←hi,effective_proxy_safe_profile_phase hD hz]
  have hE (J : Finset (Fin 3)) : E J=(∏ i∈J,a i)*(1-∑ i∈J,Z J i) :=
    effective_tetra_native_moment_recast μ J τ (hp J)
  have e₀ := hE {0}
  have e₁ := hE {1}
  have e₂ := hE {2}
  have eP := hE {1,2}
  have eAll := hE {0,1,2}
  simp only [Finset.prod_singleton,Finset.sum_singleton] at e₀ e₁ e₂
  have h12 : (1:Fin 3)∉({2}:Finset (Fin 3)) := by decide
  have h012 : (0:Fin 3)∉({1,2}:Finset (Fin 3)) := by decide
  simp only [Finset.prod_insert h12,Finset.sum_insert h12,Finset.prod_insert h012,
    Finset.sum_insert h012,Finset.prod_singleton,Finset.sum_singleton] at eP eAll
  have hFactor := effective_proxy_tetra_half_brace_factor (E {0}) (E {1}) (E {2}) (E {0,1,2}) (E {1,2})
    (x:=Z {0} 0) (s:=Z {1} 1) (t:=Z {2} 2)
    (xyz:=Z {0,1,2} 0+Z {0,1,2} 1+Z {0,1,2} 2) (xy:=Z {1,2} 1+Z {1,2} 2)
    e₀ e₁ e₂ (eAll.trans (by ring)) eP rfl
  rw [hFactor.1,hFactor.2]
  exact effective_proxy_tetra_half_brace_sharp_phase hD hu hv hvu (hA 0 u hu rfl)
    (hA 1 v hv rfl) (hA 2 v hv rfl) hZ₀.1 hZ₁.1 hZ₂.1 hZ₀.2 hZ₁.2 hZ₂.2 hP₁.2 hP₂.2
    hB₀.2.2.2 (hB₁.2.2.2.trans hUE) (hB₂.2.2.2.trans hUE)

#print axioms effective_tetra_native_packed_half_brace_phase
end
end JSP960.TrueFourCycle

