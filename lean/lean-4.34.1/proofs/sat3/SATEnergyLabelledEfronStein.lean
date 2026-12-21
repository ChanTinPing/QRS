module

public import SATEnergyMeasuredEfronStein
@[expose] public section

/-! Measured Efron--Stein in literal coordinates of a finite measured
shape. The empty frontier is included. -/
noncomputable section
open scoped Classical BigOperators
open MeasureTheory Finset
namespace Response.SATModel.EnergyBridge

variable {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
variable {I : Type} [Fintype I]

def physicalProd (I : Type) [Fintype I] : Measure (I → Ω) :=
  Measure.pi (fun _ : I => μ)

instance physicalProd_probability (I : Type) [Fintype I] :
    IsProbabilityMeasure (physicalProd μ I) := by
  unfold physicalProd
  infer_instance

def physicalEffect (f : (I→Ω) → ℝ) (i : I) : ℝ :=
  ∫ a,∫ x,(f a-f (Function.update a i x))^2 ∂μ ∂physicalProd μ I

theorem physicalVariance_tensor (f : (I→Ω)→ℝ) (hf : Measurable f)
    {K : ℝ} (hK : ∀ a,‖f a‖≤K) :
    stationaryVar (physicalProd μ I) f ≤ (∑ i,physicalEffect μ f i)/2 := by
  let N := Fintype.card I
  let e := Fintype.equivFin I
  cases hN : N with
  | zero =>
    let _ : IsEmpty I := Fintype.card_eq_zero_iff.mp hN
    let a : I→Ω := fun i => isEmptyElim i
    have he : f=fun _ => f a := funext (fun b => congrArg f (Subsingleton.elim b a))
    rw [he]
    simp [stationaryVar]
  | succ n =>
    let ψ : Fin (n+1) ≃ I := (finCongr hN.symm).trans e.symm
    let E := MeasurableEquiv.piCongrLeft (fun _ : I => Ω) ψ
    have hE : MeasurePreserving E (piReport μ (n+1)) (physicalProd μ I) :=
      measurePreserving_piCongrLeft (fun _ : I => μ) ψ
    let g := f ∘ E
    have hDep (a b : Fin (n+1)→Ω) (h : ∀ i∈univ,a i=b i) : g a=g b := by
      rw [show a=b from funext (fun i => h i (mem_univ _))]
    have h := actualVariance_tensor μ univ g (hf.comp E.measurable) (fun a => hK (E a)) hDep
    have hV : stationaryVar (physicalProd μ I) f = stationaryVar (piReport μ (n+1)) g := by
      unfold stationaryVar g
      rw [← hE.map_eq,integral_map E.measurable.aemeasurable hf.aestronglyMeasurable,
        integral_map E.measurable.aemeasurable (hf.pow_const _).aestronglyMeasurable]
      rfl
    rw [hV]
    refine h.trans_eq (congrArg (fun x : ℝ => x/2) ?_)
    rw [← ψ.sum_comp (physicalEffect μ f)]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have hU (a : Fin (n+1)→Ω) (x : Ω) :
        E (Function.update a i x) = Function.update (E a) (ψ i) x := by
      funext j
      obtain ⟨k,rfl⟩ := ψ.surjective j
      have hE' (u : Fin (n+1)→Ω) (i : Fin (n+1)) : E u (ψ i)=u i :=
        MeasurableEquiv.piCongrLeft_apply_apply ψ (β:=fun _ : I => Ω) u i
      rw [hE']
      by_cases h : k=i
      · subst k; simp
      · rw [Function.update_of_ne h,Function.update_of_ne (fun hh => h (ψ.injective hh)),hE']
    unfold actualEffectAt physicalEffect g
    simp only [Function.comp_apply,hU]
    rw [← hE.map_eq]
    let F := fun a : I→Ω => ∫ x,(f a-f (Function.update a (ψ i) x))^2 ∂μ
    have hFm : Measurable F := by
      have hm : Measurable (fun p : (I→Ω)×Ω =>
          (f p.1-f (Function.update p.1 (ψ i) p.2))^2) :=
        ((hf.comp measurable_fst).sub (hf.comp measurable_update')).pow_const _
      exact hm.stronglyMeasurable.integral_prod_right'.measurable
    exact (integral_map E.measurable.aemeasurable hFm.aestronglyMeasurable).symm

#print axioms physicalVariance_tensor
end Response.SATModel.EnergyBridge
