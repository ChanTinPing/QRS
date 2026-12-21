module

public import TrueFourCycleEffectiveSignedResourceProxyTetraNativeHalfBrace
@[expose] public section

namespace JSP960.TrueFourCycle
open Set MeasureTheory Finset JSP960.BookPrivateCavity
open scoped Classical BigOperators
noncomputable section

theorem effective_tetra_native_pair_covariance_phase (μ : TetraPortKey→Measure ℝ)
    [∀ i,IsProbabilityMeasure (μ i)] (τ : Fin 3→ℝ) {i j : Fin 3} (hij : i≠j)
    {D v : ℝ} (hD : 0<D) (hv : 0≤v) (hi : τ i=effectiveLinkPhysicalTime D v)
    (hj : τ j=effectiveLinkPhysicalTime D v) (hτ : ∀ k,τ k∈Icc (0:ℝ) 1)
    (hCont : ∀ e,ContinuousOn (offLifetimeTail (μ e)) (Icc 0 1))
    (hQ : ∀ e,∀ s∈Icc (0:ℝ) 1,
      0<offLifetimeTail (μ e) s ∧ offLifetimeTail (μ e) s≤2*effectiveProxySafeProfile D s) :
    let E := effectiveTetraNativeMoment μ τ
    |E {i,j}-E {i}*E {j}|≤(512/D^2)*Real.exp (-v) := by
  intro E
  have hp (J : Finset (Fin 3)) (k : Fin 3) (_ : k∈J) : μ (.inl k) (Ioi (τ k))≠0 := by
    intro h
    have H := (hQ (.inl k) _ (hτ k)).1
    rw [offLifetimeTail,h,ENNReal.toReal_zero] at H
    exact (lt_irrefl _ H)
  let Z (J : Finset (Fin 3)) (k : Fin 3) := effectiveTetraNativeSealedWinningMass μ τ J k
  let b (k : Fin 3) := effectiveTetraNativeBare μ τ k
  let a (k : Fin 3) := offLifetimeTail (μ (.inl k)) (τ k)
  have hWB (J : Finset (Fin 3)) (k : Fin 3) (hk : k∈J) (hkτ : τ k=effectiveLinkPhysicalTime D v) :
      b k≤4*v/D ∧ 0≤Z J k ∧ Z J k≤b k ∧ |Z J k-b k|≤16*Real.exp v/D^2 :=
    effective_tetra_native_any_winner_budget μ J hk τ hτ (hp J) hCont hD hv hkτ.symm
      (fun e s hs=>(hQ (.inr e) s hs).2)
  have Zi := hWB {i} i (by simp) hi
  have Zj := hWB {j} j (by simp) hj
  have Pi := hWB {i,j} i (by simp) hi
  have Pj := hWB {i,j} j (by simp) hj
  have hAB (k : Fin 3) (hk : τ k=effectiveLinkPhysicalTime D v) : 0≤a k ∧ a k≤2*Real.exp (-v) := by
    have H := hQ (.inl k) _ (hτ k)
    refine ⟨H.1.le,H.2.trans_eq ?_⟩
    rw [hk,effective_proxy_safe_profile_phase hD hv]
  have hE (J : Finset (Fin 3)) : E J=(∏ k∈J,a k)*(1-∑ k∈J,Z J k) :=
    effective_tetra_native_moment_recast μ J τ (hp J)
  have Ei := hE {i}
  have Ej := hE {j}
  have Eij := hE {i,j}
  have hN : i∉({j}:Finset (Fin 3)) := by simpa using hij
  simp only [Finset.prod_singleton,Finset.sum_singleton] at Ei Ej
  simp only [Finset.prod_insert hN,Finset.sum_insert hN,Finset.prod_singleton,Finset.sum_singleton] at Eij
  have hDev : |-(Z {i,j} i+Z {i,j} j)+Z {i} i+Z {j} j|≤64*Real.exp v/D^2 := by
    rw [show -(Z {i,j} i+Z {i,j} j)+Z {i} i+Z {j} j =
      ((Z {i} i-b i)-(Z {i,j} i-b i))+((Z {j} j-b j)-(Z {i,j} j-b j)) by ring]
    exact (abs_add_le _ _).trans ((add_le_add
      ((abs_sub _ _).trans (add_le_add Zi.2.2.2 Pi.2.2.2))
      ((abs_sub _ _).trans (add_le_add Zj.2.2.2 Pj.2.2.2))).trans_eq (by ring))
  rw [Ei,Ej,Eij,show a i*a j*(1-(Z {i,j} i+Z {i,j} j))-
      a i*(1-Z {i} i)*(a j*(1-Z {j} j)) =
    a i*a j*(-(Z {i,j} i+Z {i,j} j)+Z {i} i+Z {j} j-Z {i} i*Z {j} j) by ring]
  have H := effective_proxy_tetra_contrast_sharp_phase (a:=0) (x:=0) (xyz:=0) (xy:=0) (u:=v)
    hD hv hv (by constructor <;> positivity) (hAB i hi) (hAB j hj)
    (by constructor <;> positivity) (by constructor <;> positivity)
    ⟨Zi.2.1,Zi.2.2.1.trans Zi.1,Zj.2.1,Zj.2.2.1.trans Zj.1⟩
    (by simp; positivity) hDev
  exact H.2

#print axioms effective_tetra_native_pair_covariance_phase
end
end JSP960.TrueFourCycle

