module

public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.WithDensity
@[expose] public section

/-! When the incoming reports are independently drawn given one fixed
word, their actual per-port Radon–Nikodym densities multiply against the
common independent base. This is an equality of finite product measures,
not a declaration of independence after mixing over words. -/
noncomputable section
open scoped Classical ENNReal BigOperators
open Set Filter Finset MeasureTheory
namespace Response.SATModel.ReverseReport

private theorem ofReal_finset_product {I : Type*} (s : Finset I) (g : I→ℝ)
    (h : ∀ i,0≤g i) :
    ENNReal.ofReal (∏ i∈s,g i) = ∏ i∈s,ENNReal.ofReal (g i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [prod_insert hi,prod_insert hi,ENNReal.ofReal_mul (h i),ih]

theorem pi_withDensity_actual_independent {I : Type*} {X : I→Type*} [Fintype I]
    [∀ i,MeasurableSpace (X i)]
    (μ : ∀ i,Measure (X i)) [∀ i,SigmaFinite (μ i)]
    (f : ∀ i,X i→ℝ) (hInt : ∀ i,Integrable (f i) (μ i)) (hPos : ∀ i x,0≤f i x) :
    Measure.pi (fun i=>(μ i).withDensity (fun x=>ENNReal.ofReal (f i x))) =
      (Measure.pi μ).withDensity (fun x=>ENNReal.ofReal (∏ i,f i (x i))) := by
  let ν := fun i=>(μ i).withDensity (fun x=>ENNReal.ofReal (f i x))
  let _ : ∀ i,IsFiniteMeasure (ν i) := fun i=>⟨by
    change (μ i).withDensity (fun x=>ENNReal.ofReal (f i x)) Set.univ < ∞
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hInt i) (Eventually.of_forall (hPos i))]
    exact ENNReal.ofReal_lt_top⟩
  let _ : ∀ i,SigmaFinite (ν i) := fun i=>inferInstance
  change Measure.pi ν=_
  apply Measure.pi_eq
  intro S hS
  have he (i : I) : ν i (S i) = ENNReal.ofReal (∫ x in S i,f i x ∂(μ i)) := by
    change ((μ i).withDensity (fun x=>ENNReal.ofReal (f i x))) (S i)=_
    rw [withDensity_apply _ (hS i)]
    exact (ofReal_integral_eq_lintegral_ofReal (hInt i).integrableOn
      (Eventually.of_forall (hPos i))).symm
  simp_rw [he]
  rw [withDensity_apply _ (MeasurableSet.univ_pi hS),Measure.restrict_pi_pi]
  have hh : Integrable (fun x : ∀ i,X i=>∏ i,f i (x i))
      (Measure.pi (fun i=>(μ i).restrict (S i))) :=
    Integrable.fintype_prod_dep (fun i=>(hInt i).integrableOn)
  rw [← ofReal_integral_eq_lintegral_ofReal hh (Eventually.of_forall (fun x=>prod_nonneg (fun i _=>hPos i (x i)))),
    integral_fintype_prod_eq_prod]
  exact ofReal_finset_product _ _ (fun i=>integral_nonneg (hPos i))

#print axioms pi_withDensity_actual_independent
end Response.SATModel.ReverseReport

