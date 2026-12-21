module

public import BookPrivateCavitySameMStaticTrueDegreeGateAncestralPrefix
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset MeasureTheory Set
open scoped Classical BigOperators ENNReal
noncomputable section

def degreeGateCoordinateCollapse {I : Type*} (x : (I→Bool)×(I→ℝ)) : I→ℝ :=
  fun i=>degreeGateCollapseBit (x.1 i,x.2 i)

theorem degree_gate_coordinate_collapse_measurable {I : Type*} :
    Measurable (degreeGateCoordinateCollapse (I:=I)) := by
  apply measurable_pi_lambda
  intro i
  exact measurable_degree_gate_collapse.comp
    (((measurable_pi_apply i).comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd))

theorem degree_gate_coordinate_collapse_law {I : Type*} [Fintype I] (c : I→ℝ≥0∞)
    (hc : ∀ i,c i≤1) :
    MeasurePreserving degreeGateCoordinateCollapse
      ((Measure.pi fun i=>degreeGateBitLaw (c i)).prod (Measure.pi fun _ : I=>clockMeasure))
      (Measure.pi fun i=>degreeGateZeroClock (c i)) := by
  letI (i : I) : Fact (c i≤1) := ⟨hc i⟩
  letI (i : I) : IsProbabilityMeasure (degreeGateBitLaw (c i)) := inferInstance
  letI (i : I) : SigmaFinite (degreeGateBitLaw (c i)) := inferInstance
  letI (_ : I) : SigmaFinite clockMeasure := inferInstance
  refine ⟨degree_gate_coordinate_collapse_measurable,?_⟩
  have hm := measurePreserving_arrowProdEquivProdArrow Bool ℝ I (fun i=>degreeGateBitLaw (c i))
    (fun _=>clockMeasure)
  rw [←hm.map_eq,Measure.map_map degree_gate_coordinate_collapse_measurable hm.measurable]
  exact degree_gate_clock_product_collapse c hc

def degreeGateCoinPick {I : Type*} [Fintype I] (b : I→Bool) : Finset I :=
  Finset.univ.filter (fun i=>b i=true)

theorem degree_gate_coin_law_singleton {I : Type*} [Fintype I] [DecidableEq I]
    (A : Finset I) (a : ℝ≥0∞) (ha : a≤1) (b : I→Bool) :
    ((Measure.pi fun i=>degreeGateBitLaw (if i∈A then a else 0)) {b}).toReal =
      if degreeGateCoinPick b⊆A then degreeGateSelectionWeight a.toReal A (degreeGateCoinPick b) else 0 := by
  let c (i : I) := if i∈A then a else 0
  have hC (i : I) : c i≤1 := by by_cases h : i∈A <;> simp [c,h,ha]
  letI (i : I) : Fact (c i≤1) := ⟨hC i⟩
  letI (i : I) : IsProbabilityMeasure (degreeGateBitLaw (c i)) := inferInstance
  have hb : ({b} : Set (I→Bool))=Set.univ.pi (fun i=>{b i}) := by
    ext x
    simp only [Set.mem_singleton_iff,Set.mem_univ_pi]
    exact funext_iff
  change ((Measure.pi fun i=>degreeGateBitLaw (c i)) {b}).toReal=_
  rw [hb,Measure.pi_pi,ENNReal.toReal_prod]
  have hAt (i : I) : (degreeGateBitLaw (c i) {b i}).toReal =
      if b i then (c i).toReal else 1-(c i).toReal := by
    cases hb : b i <;> simp [degreeGateBitLaw,hb,Measure.add_apply,ENNReal.toReal_sub_of_le (hC i) ENNReal.one_ne_top]
  simp_rw [hAt]
  by_cases hA : degreeGateCoinPick b⊆A
  · rw [if_pos hA]
    have hOut : ∀ i∈(Finset.univ : Finset I),i∉A→(if b i then (c i).toReal else 1-(c i).toReal)=1 := by
      intro i _ hi
      have hb : b i=false := by
        cases hb : b i
        · rfl
        · exact False.elim (hi (hA (mem_filter.mpr ⟨mem_univ _,hb⟩)))
      simp [hb,hi,c]
    rw [←Finset.prod_subset (Finset.subset_univ A) hOut]
    unfold degreeGateSelectionWeight
    apply Finset.prod_congr rfl
    intro i hi
    cases hb : b i <;> simp [degreeGateCoinPick,hb,c,hi]
  · rw [if_neg hA]
    obtain ⟨i,hi,hNot⟩ := Finset.not_subset.mp hA
    have hb := (mem_filter.mp hi).2
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [c,hNot,hb]

theorem degree_gate_coin_law_average {I : Type*} [Fintype I] [DecidableEq I]
    (A : Finset I) (a : ℝ≥0∞) (ha : a≤1) (q : Finset I→ℝ) :
    (∑ b : I→Bool,((Measure.pi fun i=>degreeGateBitLaw (if i∈A then a else 0)) {b}).toReal*
      q (degreeGateCoinPick b)) = degreeGateMean q A.toList ∅ a.toReal := by
  let bValid (b : I→Bool) := degreeGateCoinPick b⊆A
  rw [degree_gate_mean_is_bernoulli_sum q _ (Finset.nodup_toList _) ∅ _]
  simp only [empty_union,toList_toFinset]
  have hTerm (b : I→Bool) :
      ((Measure.pi fun i=>degreeGateBitLaw (if i∈A then a else 0)) {b}).toReal*q (degreeGateCoinPick b) =
      if bValid b then degreeGateSelectionWeight a.toReal A (degreeGateCoinPick b)*q (degreeGateCoinPick b) else 0 := by
    rw [degree_gate_coin_law_singleton A a ha]
    by_cases h : bValid b <;> simp_all [bValid]
  simp_rw [hTerm]
  rw [←Finset.sum_filter,←Finset.sum_subtype_eq_sum_filter]
  have hU : (Finset.univ : Finset (I→Bool)).subtype bValid=Finset.univ := by ext b; simp
  rw [hU]
  conv_rhs => rw [←Finset.sum_coe_sort]
  simp only [Finset.empty_union]
  let E : {b // bValid b}≃↥(A.powerset) := {
    toFun := fun b=>⟨degreeGateCoinPick b.1,mem_powerset.mpr b.2⟩
    invFun := fun S=>⟨fun i=>decide (i∈S.1),by
      intro i hi
      exact (mem_powerset.mp S.2) (of_decide_eq_true (mem_filter.mp hi).2)⟩
    left_inv := by
      intro b
      apply Subtype.ext
      funext i
      cases hbi : b.1 i <;> simp [degreeGateCoinPick,hbi]
    right_inv := by
      intro S
      apply Subtype.ext
      ext i
      simp [degreeGateCoinPick] }
  exact Fintype.sum_equiv E
    (fun b=>degreeGateSelectionWeight a.toReal A (degreeGateCoinPick b.1)*q (degreeGateCoinPick b.1))
    (fun S=>degreeGateSelectionWeight a.toReal A S.1*q S.1) (fun _=>rfl)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
