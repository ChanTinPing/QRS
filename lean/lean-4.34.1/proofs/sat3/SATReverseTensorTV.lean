module

public import SATReverseCountableConditionalTV
public import Mathlib.MeasureTheory.Constructions.Pi
@[expose] public section

/-! Exact-coefficient total-variation transport for a changing warning.
There is no factor 2 per branching step. -/
noncomputable section
open scoped Classical ENNReal ProbabilityTheory
open MeasureTheory ProbabilityTheory InformationTheory
namespace Response.SATModel.ReverseReport

variable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]

theorem tv_triangle (P Q R : Measure A)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    jointEventTV P R ≤ jointEventTV P Q + jointEventTV Q R := by
  apply csSup_le (eventValues_nonempty ..)
  rintro x ⟨s,hs,rfl⟩
  linarith only [event_le_jointEventTV P Q hs,event_le_jointEventTV Q R hs]

theorem tv_map (P Q : Measure A) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {g : A→B} (hg : Measurable g) :
    jointEventTV (P.map g) (Q.map g) ≤ jointEventTV P Q := by
  apply csSup_le (eventValues_nonempty ..)
  rintro x ⟨s,hs,rfl⟩
  rw [Measure.real,Measure.real,Measure.map_apply hg hs,Measure.map_apply hg hs]
  exact event_le_jointEventTV P Q (hg hs)

theorem event_tv_enn (P Q : Measure A) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {s : Set A} (hs : MeasurableSet s) :
    P s ≤ Q s + ENNReal.ofReal (jointEventTV P Q) := by
  apply (ENNReal.toReal_le_toReal (measure_ne_top P s)
    (ENNReal.add_ne_top.mpr ⟨measure_ne_top Q s,ENNReal.ofReal_ne_top⟩)).mp
  rw [ENNReal.toReal_add (measure_ne_top Q s) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (jointEventTV_nonneg P Q),add_comm]
  exact sub_le_iff_le_add.mp (event_le_jointEventTV P Q hs)

theorem tv_same_left (P : Measure A) (M N : Measure B)
    [IsProbabilityMeasure P] [IsProbabilityMeasure M] [IsProbabilityMeasure N] :
    jointEventTV (P.prod M) (P.prod N) ≤ jointEventTV M N := by
  apply csSup_le (eventValues_nonempty ..)
  rintro x ⟨s,hs,rfl⟩
  have h : (P.prod M) s ≤ (P.prod N) s + ENNReal.ofReal (jointEventTV M N) := by
    rw [Measure.prod_apply hs,Measure.prod_apply hs]
    refine le_trans (lintegral_mono (μ:=P) (fun a=>event_tv_enn M N
      ((measurable_const.prodMk measurable_id) hs : MeasurableSet (Prod.mk a ⁻¹' s)))) ?_
    rw [lintegral_add_left (measurable_measure_prodMk_left hs),lintegral_const,measure_univ,mul_one]
  apply sub_le_iff_le_add.mpr
  rw [add_comm]
  have hh := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
    ⟨measure_ne_top _ _,ENNReal.ofReal_ne_top⟩) h
  rwa [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (jointEventTV_nonneg M N)] at hh

theorem product_tv_bound (P Q : Measure A) (M N : Measure B)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure M] [IsProbabilityMeasure N] :
    jointEventTV (P.prod M) (Q.prod N) ≤ jointEventTV P Q + jointEventTV M N := by
  refine (tv_triangle _ (Q.prod M) _).trans (add_le_add ?_ (tv_same_left Q M N))
  have h := tv_map (M.prod P) (M.prod Q) measurable_swap
  rw [Measure.prod_swap,Measure.prod_swap] at h
  exact h.trans (tv_same_left M P Q)

theorem tv_self (P : Measure A) [IsProbabilityMeasure P] : jointEventTV P P=0 := by
  refine le_antisymm (csSup_le (eventValues_nonempty ..) ?_) (jointEventTV_nonneg ..)
  rintro x ⟨s,_,rfl⟩
  exact sub_nonpos.mpr le_rfl

theorem finite_tensor_tv (n : ℕ) (P Q : Fin n→Measure A)
    [∀ i,IsProbabilityMeasure (P i)] [∀ i,IsProbabilityMeasure (Q i)] :
    jointEventTV (Measure.pi P) (Measure.pi Q) ≤ ∑ i,jointEventTV (P i) (Q i) := by
  induction n with
  | zero =>
    have h : P=Q := funext (fun i=>Fin.elim0 i)
    subst Q
    simp [tv_self]
  | succ n ih =>
    let i := (0 : Fin (n+1))
    let M := fun j=>P (i.succAbove j)
    let N := fun j=>Q (i.succAbove j)
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1)=>A) i
    have he := tv_map ((P i).prod (Measure.pi M)) ((Q i).prod (Measure.pi N))
      e.symm.measurable
    rw [(measurePreserving_piFinSuccAbove P i).symm.map_eq,
      (measurePreserving_piFinSuccAbove Q i).symm.map_eq] at he
    refine he.trans ((product_tv_bound _ _ _ _).trans ?_)
    rw [Fin.sum_univ_succ]
    refine add_le_add le_rfl ?_
    simpa only [M,N,i,Fin.succAbove_zero] using ih M N

theorem tensor_tv {ι : Type*} [Fintype ι] (P Q : ι→Measure A)
    [∀ i,IsProbabilityMeasure (P i)] [∀ i,IsProbabilityMeasure (Q i)] :
    jointEventTV (Measure.pi P) (Measure.pi Q) ≤ ∑ i,jointEventTV (P i) (Q i) := by
  let e := (Fintype.equivFin ι).symm
  have he := tv_map (Measure.pi (fun i=>P (e i))) (Measure.pi (fun i=>Q (e i)))
    (MeasurableEquiv.piCongrLeft (fun _=>A) e).measurable
  rw [Measure.pi_map_piCongrLeft e P,Measure.pi_map_piCongrLeft e Q] at he
  exact he.trans ((finite_tensor_tv _ (fun i=>P (e i)) (fun i=>Q (e i))).trans_eq
    (e.sum_comp fun i=>jointEventTV (P i) (Q i)))

#print axioms tensor_tv
end Response.SATModel.ReverseReport
