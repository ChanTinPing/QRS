module

public import TrueFourCycleRestoreGateMarkPerturbation
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset Set MeasureTheory JSP960.BookPrivateCavity JSP960.BookSingleSurvival.OffPathTiming
open scoped BigOperators Classical
noncomputable section

/-- For a selected surviving terminal slot the threshold is 1. For
    its complement the original gate threshold stays in the product.
    This identity does not divide by a survival probability. -/
theorem restore_weighted_masked_product {I : Type*} [Fintype I] [DecidableEq I]
    (K : Finset I) (v w : I→ℝ) :
    (∏ i,(restoreKillMask K v i+w i))-(∏ i,(v i+w i)) =
    -∑ J : Finset I,if (J∩K).Nonempty then (∏ i∈J,v i)*(∏ i∈Jᶜ,w i) else 0 := by
  rw [Fintype.prod_add (restoreKillMask K v) w,Fintype.prod_add v w,
    ←Finset.sum_neg_distrib,←Finset.sum_sub_distrib]
  refine sum_congr rfl fun J _=>?_
  rw [restore_killed_mon_prod]
  by_cases h : (J∩K).Nonempty <;> simp [h]

theorem restore_gate_benchmark_cut_product (K l J : Finset (Fin 4)) (D c t : ℝ) (ht : t≤1) :
    (-c)^Jᶜ.card*(∏ i,restoreSupportedBenchmarkCut l D i
      (restoreBoostedProbe J (restoreGateProbe K t) i)) =
      benchmark D t*
        (∏ i∈J,(if i∈l then benchmark D 1 else 0))*
        (∏ i∈Jᶜ,(-c)*(if i∈K then if i∈l then benchmark D t else 0 else 1)) := by
  let r (i : RestorePorts) := restoreBoostedProbe J (restoreGateProbe K t) i
  let v (i : Fin 4) := if i∈l then benchmark D 1 else 0
  let w (i : Fin 4) := if i∈K then if i∈l then benchmark D t else 0 else 1
  have hR (i : Fin 4) : restoreSupportedBenchmarkCut l D (.inl i) (r (.inl i)) =
      if i∈J then v i else w i := by
    by_cases hJ : i∈J <;> by_cases hK : i∈K <;> by_cases hl : i∈l <;>
      simp [r,restoreBoostedProbe,restoreJoinCut,restoreGateProbe,restoreRimSlotCut,
        restoreSupportedBenchmarkCut,hJ,hK,hl,v,w,max_eq_left ht]
  have hCh : restoreSupportedBenchmarkCut l D (.inr ()) (r (.inr ()))=benchmark D t := rfl
  rw [Fintype.prod_sum_type]
  simp only [Fintype.prod_unique,show (default : Unit)=() by rfl,show r (.inr ())=some t from rfl,restoreSupportedBenchmarkCut]
  change (-c)^Jᶜ.card*( (∏ i : Fin 4,restoreSupportedBenchmarkCut l D (.inl i) (r (.inl i)))*benchmark D t)=_
  simp_rw [hR]
  have hπ : (∏ i,if i∈J then v i else w i)=(∏ i∈J,v i)*(∏ i∈Jᶜ,w i) := by
    rw [←Finset.prod_sdiff (subset_univ J)]
    have hN : (Finset.univ\J)=Jᶜ := rfl
    rw [hN]
    simp only [show (∏ i∈Jᶜ,if i∈J then v i else w i)=(∏ i∈Jᶜ,w i) from
      prod_congr rfl (fun i hi=>if_neg (Finset.mem_compl.mp hi)),
      show (∏ i∈J,if i∈J then v i else w i)=(∏ i∈J,v i) from
      prod_congr rfl (fun i hi=>if_pos hi)]
    ring
  rw [hπ,Finset.prod_mul_distrib,Finset.prod_const]
  ring

/-- The homogeneous ordinary substitution preserves the original
    signed difference, and only now gives a product of scalar
    one-resource tails. -/
theorem restore_one_gate_homogeneous_exact
    (K l : Finset (Fin 4)) (D c t : ℝ) (ht : t≤1) :
    let v (i : Fin 4) := if i∈l then benchmark D 1 else 0
    let w (i : Fin 4) := (-c)*(if i∈K then if i∈l then benchmark D t else 0 else 1)
    restoreGateInnerPolynomial c K (restoreGateProbe K t) (restoreSupportedBenchmarkCut l D) =
      benchmark D t*((∏ i,(restoreKillMask K v i+w i))-(∏ i,(v i+w i))) := by
  intro v w
  unfold restoreGateInnerPolynomial
  rw [restore_weighted_masked_product,mul_neg,Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun J _=>?_
  by_cases h : (J∩K).Nonempty
  · rw [if_pos h,if_pos h,restore_gate_benchmark_cut_product K l J D c t ht]
    ring
  · simp [h]

theorem restore_one_gate_left_scalar (l : Finset (Fin 4))
    (h₀ : (0:Fin 4)∈l) (h₁ : (1:Fin 4)∈l) (D c t : ℝ) (ht : t≤1) :
    let v (i : Fin 4) := if i∈l then benchmark D 1 else 0
    let Q := benchmark D 1
    restoreGateInnerPolynomial c ({0,1}:Finset (Fin 4)) (restoreGateProbe {0,1} t)
      (restoreSupportedBenchmarkCut l D) =
      (-(Q^2)*benchmark D t+2*c*Q*(benchmark D t)^2)*((v 2-c)*(v 3-c)) := by
  intro v Q
  rw [restore_one_gate_homogeneous_exact _ _ _ _ _ ht]
  simp only [Fin.prod_univ_four,restoreKillMask,Finset.mem_insert,Finset.mem_singleton,show (0:Fin 4)≠1 by decide,
    show (1:Fin 4)≠0 by decide,show (2:Fin 4)≠0 by decide,show (2:Fin 4)≠1 by decide,
    show (3:Fin 4)≠0 by decide,show (3:Fin 4)≠1 by decide,true_or,false_or,
    if_true,if_false,h₀,h₁,mul_one,zero_add]
  unfold v Q
  ring

theorem restore_one_gate_right_scalar (l : Finset (Fin 4))
    (h₂ : (2:Fin 4)∈l) (h₃ : (3:Fin 4)∈l) (D c t : ℝ) (ht : t≤1) :
    let v (i : Fin 4) := if i∈l then benchmark D 1 else 0
    let Q := benchmark D 1
    restoreGateInnerPolynomial c ({2,3}:Finset (Fin 4)) (restoreGateProbe {2,3} t)
      (restoreSupportedBenchmarkCut l D) =
      (-(Q^2)*benchmark D t+2*c*Q*(benchmark D t)^2)*((v 0-c)*(v 1-c)) := by
  intro v Q
  rw [restore_one_gate_homogeneous_exact _ _ _ _ _ ht]
  simp only [Fin.prod_univ_four,restoreKillMask,Finset.mem_insert,Finset.mem_singleton,
    show (0:Fin 4)≠2 by decide,show (0:Fin 4)≠3 by decide,show (1:Fin 4)≠2 by decide,
    show (1:Fin 4)≠3 by decide,show (3:Fin 4)≠2 by decide,
    true_or,false_or,if_true,if_false,h₂,h₃,mul_one,zero_add]
  unfold v Q
  ring

end
end JSP960.TrueFourCycle
