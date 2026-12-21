module

public import SATEnergyMeasuredVarianceStep
@[expose] public section

/-! Measured Efron--Stein for every fixed finite set of independent
stationary frontier values. Repeated occurrences of a coordinate are
refreshed together. No cutoff on the scalar prior is used. -/
noncomputable section
open scoped Classical BigOperators
open MeasureTheory Finset
namespace Response.SATModel.EnergyBridge

variable {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
variable {n : ℕ}

theorem integral_sq_jensen (f : Ω → ℝ) (hf : Measurable f) {K : ℝ}
    (hK : ∀ a,‖f a‖≤K) :
    (∫ a,f a ∂μ)^2≤∫ a,f a^2 ∂μ := by
  have h : 0≤∫ a,(f a-(∫ b,f b ∂μ))^2 ∂μ := integral_nonneg (fun a => sq_nonneg _)
  rw [scalar_variance_integral μ f hf hK] at h
  exact sub_nonneg.mp h

omit [MeasurableSpace Ω] in
theorem actualUpdate_commute (a : Fin (n+1)→Ω) {i j : Fin (n+1)} (h : i≠j) (x y : Ω) :
    Function.update (Function.update a i x) j y=
      Function.update (Function.update a j y) i x := by
  funext t
  by_cases h₁ : t=i
  · subst t; simp [Function.update_of_ne h]
  by_cases h₂ : t=j
  · subst t; simp [Function.update_of_ne (Ne.symm h)]
  simp [Function.update_of_ne h₁,Function.update_of_ne h₂]

set_option maxHeartbeats 800000 in
theorem effectAt_after_otherIntegrate {i j : Fin (n+1)} (hij : i≠j)
    (f : (Fin (n+1)→Ω) → ℝ) (hf : Measurable f) {K : ℝ} (hK : ∀ a,‖f a‖≤K) :
    actualEffectAt μ j (actualIntegrateAt μ i f)≤actualEffectAt μ j f := by
  let T := piReport μ (n+1)
  let g := actualIntegrateAt μ i f
  let L := fun (a : Fin (n+1)→Ω) (y : Ω) => (g a-g (Function.update a j y))^2
  let R := fun (a : Fin (n+1)→Ω) (y : Ω) => (f a-f (Function.update a j y))^2
  let C := fun (a : Fin (n+1)→Ω) (y : Ω) => ∫ x,R (Function.update a i x) y ∂μ
  have hg := actualIntegrateAt_measurable μ i f hf
  have hGB := actualIntegrateAt_bound μ i f hf hK
  have hLm : Measurable (Function.uncurry L) := by
    exact ((hg.comp measurable_fst).sub (hg.comp measurable_update')).pow_const _
  have hRm : Measurable (Function.uncurry R) := by
    exact ((hf.comp measurable_fst).sub (hf.comp measurable_update')).pow_const _
  have hRB (a : Fin (n+1)→Ω) (y : Ω) : ‖R a y‖≤(K+K)^2 := by
    unfold R
    rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le ..).trans (add_le_add (hK _) (hK _))) _
  have hLB (a : Fin (n+1)→Ω) (y : Ω) : ‖L a y‖≤(K+K)^2 := by
    unfold L
    rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le ..).trans (add_le_add (hGB _) (hGB _))) _
  have hRK : Measurable (fun p : ((Fin (n+1)→Ω)×Ω)×Ω => R (Function.update p.1.1 i p.2) p.1.2) := by
    exact hRm.comp ((measurable_update'.comp
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).prodMk
      (measurable_snd.comp measurable_fst))
  have hCm : Measurable (Function.uncurry C) := hRK.stronglyMeasurable.integral_prod_right'.measurable
  have hCB (a : Fin (n+1)→Ω) (y : Ω) : ‖C a y‖≤(K+K)^2 := by
    unfold C
    exact uniformBound_integral μ _ (hRK.comp (measurable_prodMk_left (x:=(a,y)))) (fun _ => hRB _ _)
  have hJ (a : Fin (n+1)→Ω) (y : Ω) : L a y≤C a y := by
    let F := fun x : Ω => f (Function.update a i x)-f (Function.update (Function.update a j y) i x)
    have hF : Measurable F := (hf.comp (measurable_update a)).sub
      (hf.comp (measurable_update (Function.update a j y)))
    have hFB (x : Ω) : ‖F x‖≤K+K := (norm_sub_le ..).trans (add_le_add (hK _) (hK _))
    have h := integral_sq_jensen μ F hF hFB
    have hE : (∫ x,F x ∂μ)=g a-g (Function.update a j y) :=
      integral_sub (uniformBound_integrable μ _ (hf.comp (measurable_update a)) (fun _ => hK _))
        (uniformBound_integrable μ _ (hf.comp (measurable_update (Function.update a j y))) (fun _ => hK _))
    rw [hE] at h
    have hc (x : Ω) : F x^2=R (Function.update a i x) y := by
      unfold F R
      rw [actualUpdate_commute a hij x y]
    simp_rw [hc] at h
    exact h
  have hiL := uniformBound_integrable (T.prod μ) _ hLm (fun p => hLB p.1 p.2)
  have hiC := uniformBound_integrable (T.prod μ) _ hCm (fun p => hCB p.1 p.2)
  let G := fun a : Fin (n+1)→Ω => ∫ y,R a y ∂μ
  have hGm : Measurable G := hRm.stronglyMeasurable.integral_prod_right'.measurable
  have hGB' (a : Fin (n+1)→Ω) : ‖G a‖≤(K+K)^2 :=
    uniformBound_integral μ _ (hRm.comp measurable_prodMk_left) (fun _ => hRB _ _)
  have hSwap (a : Fin (n+1)→Ω) : (∫ y,C a y ∂μ)= actualIntegrateAt μ i G a := by
    let fA := fun q : Ω×Ω => R (Function.update a i q.1) q.2
    have hF : Measurable fA := hRm.comp (((measurable_update a).comp measurable_fst).prodMk measurable_snd)
    have hiF := uniformBound_integrable (μ.prod μ) fA hF (fun _ => hRB _ _)
    exact (integral_prod_symm _ hiF).symm.trans (integral_prod _ hiF)
  change (∫ a,∫ y,L a y ∂μ ∂T) ≤ ∫ a,G a ∂T
  calc
    _ = ∫ p,L p.1 p.2 ∂T.prod μ := (integral_prod _ hiL).symm
    _ ≤ ∫ p,C p.1 p.2 ∂T.prod μ := integral_mono hiL hiC (fun p => hJ p.1 p.2)
    _ = ∫ a,∫ y,C a y ∂μ ∂T := integral_prod _ hiC
    _ = ∫ a,actualIntegrateAt μ i G a ∂T := integral_congr_ae (.of_forall hSwap)
    _ = _ := actualTensor_refresh μ i G hGm hGB'

theorem actualVariance_tensor (J : Finset (Fin (n+1))) (f : (Fin (n+1)→Ω) → ℝ)
    (hf : Measurable f) {K : ℝ} (hK : ∀ a,‖f a‖≤K)
    (hDep : ∀ a b,(∀ i∈J,a i=b i) → f a=f b) :
    stationaryVar (piReport μ (n+1)) f ≤ (∑ i∈J,actualEffectAt μ i f)/2 := by
  induction J using Finset.induction_on generalizing f with
  | empty =>
    have hn : Nonempty Ω := by
      by_contra h
      let _ : IsEmpty Ω := not_nonempty_iff.mp h
      have he : (Set.univ : Set Ω)=∅ := Set.eq_empty_of_isEmpty _
      have hv := measure_univ (μ:=μ)
      rw [he,measure_empty] at hv
      exact zero_ne_one hv
    obtain ⟨x⟩ := hn
    let a := fun _ : Fin (n+1) => x
    have he : f=fun _ => f a := funext (fun b => hDep b a (by simp))
    rw [he]
    simp [stationaryVar]
  | insert i J hi ih =>
    let g := actualIntegrateAt μ i f
    have hg := actualIntegrateAt_measurable μ i f hf
    have hb := actualIntegrateAt_bound μ i f hf hK
    have hD (a b : Fin (n+1)→Ω) (he : ∀ j∈J,a j=b j) : g a=g b := by
      unfold g actualIntegrateAt
      apply integral_congr_ae
      refine .of_forall (fun x => hDep _ _ (fun j hj => ?_))
      rcases mem_insert.mp hj with rfl|hm
      · simp
      · have hji : j≠i := fun e => hi (e ▸ hm)
        rw [Function.update_of_ne hji,Function.update_of_ne hji,he _ hm]
    have h₀ := ih g hg hb hD
    have h₁ : (∑ j∈J,actualEffectAt μ j g)≤∑ j∈J,actualEffectAt μ j f :=
      sum_le_sum (fun j hj => effectAt_after_otherIntegrate μ (i:=i) (j:=j) (fun e => hi (e.symm ▸ hj)) f hf hK)
    rw [actualVariance_step μ i f hf hK,sum_insert hi]
    change stationaryVar (piReport μ (n+1)) g+actualEffectAt μ i f/2≤_
    linarith only [h₀,h₁]

#print axioms effectAt_after_otherIntegrate
#print axioms actualVariance_tensor
end Response.SATModel.EnergyBridge