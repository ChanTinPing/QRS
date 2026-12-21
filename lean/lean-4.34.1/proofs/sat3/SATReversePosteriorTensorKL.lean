module

public import SATReverseClauseWordKL
public import Mathlib.MeasureTheory.Constructions.Pi
@[expose] public section

/-! Tensorizing the conditional entropy cost of finitely many independent
posterior replies. Their spaces may be continuous. -/
noncomputable section
open scoped Classical ENNReal ProbabilityTheory
open MeasureTheory ProbabilityTheory InformationTheory
namespace Response.SATModel.ReverseReport

variable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]

theorem product_kl_bound (P Q : Measure A) (M N : Measure B)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure M] [IsProbabilityMeasure N] :
    klDiv (P.prod M) (Q.prod N) ≤ klDiv P Q + klDiv M N := by
  rw [← Measure.compProd_const,← Measure.compProd_const,klDiv_compProd_eq_add,
    Measure.compProd_const,Measure.compProd_const]
  refine add_le_add le_rfl ?_
  have h := klDiv_map_le (M.prod P) (N.prod P) measurable_swap
  rwa [Measure.prod_swap,Measure.prod_swap,klDiv_prod_same_probability] at h

theorem finite_tensor_kl (n : ℕ) (P Q : Fin n→Measure A)
    [∀ i,IsProbabilityMeasure (P i)] [∀ i,IsProbabilityMeasure (Q i)] :
    klDiv (Measure.pi P) (Measure.pi Q) ≤ ∑ i,klDiv (P i) (Q i) := by
  induction n with
  | zero =>
    have h : P=Q := funext (fun i=>Fin.elim0 i)
    subst Q
    simp
  | succ n ih =>
    let i := (0 : Fin (n+1))
    let M := fun j=>P (i.succAbove j)
    let N := fun j=>Q (i.succAbove j)
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1)=>A) i
    have he := klDiv_map_le ((P i).prod (Measure.pi M)) ((Q i).prod (Measure.pi N))
      e.symm.measurable
    rw [(measurePreserving_piFinSuccAbove P i).symm.map_eq,
      (measurePreserving_piFinSuccAbove Q i).symm.map_eq] at he
    refine he.trans ((product_kl_bound _ _ _ _).trans ?_)
    rw [Fin.sum_univ_succ]
    refine add_le_add le_rfl ?_
    simpa only [M,N,i,Fin.succAbove_zero] using ih M N

theorem tensor_kl {ι : Type*} [Fintype ι] (P Q : ι→Measure A)
    [∀ i,IsProbabilityMeasure (P i)] [∀ i,IsProbabilityMeasure (Q i)] :
    klDiv (Measure.pi P) (Measure.pi Q) ≤ ∑ i,klDiv (P i) (Q i) := by
  let e := (Fintype.equivFin ι).symm
  have he := klDiv_map_le (Measure.pi (fun i=>P (e i))) (Measure.pi (fun i=>Q (e i)))
    (MeasurableEquiv.piCongrLeft (fun _=>A) e).measurable
  rw [Measure.pi_map_piCongrLeft e P,Measure.pi_map_piCongrLeft e Q] at he
  exact he.trans ((finite_tensor_kl _ (fun i=>P (e i)) (fun i=>Q (e i))).trans_eq
    (e.sum_comp fun i=>klDiv (P i) (Q i)))

#print axioms tensor_kl
end Response.SATModel.ReverseReport
