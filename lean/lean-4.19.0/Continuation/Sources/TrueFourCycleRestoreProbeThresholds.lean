module

public import TrueFourCycleRestorePrivateJointMean
public import TrueFourCycleRestoreRelativeMonomialPrice
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset Set MeasureTheory
open scoped BigOperators Classical
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

def restoreJoinCut (r s : Option ℝ) : Option ℝ :=
  match r,s with
  | none,t => t
  | t,none => t
  | some t,some u => some (max t u)

def restoreReadCut (r : Option ℝ) (x : ℝ) : Prop :=
  match r with
  | none => True
  | some t => t<x

theorem restore_read_join_cut (r s : Option ℝ) (x : ℝ) :
    restoreReadCut (restoreJoinCut r s) x ↔ restoreReadCut r x ∧ restoreReadCut s x := by
  cases r <;> cases s <;> simp [restoreJoinCut,restoreReadCut,max_lt_iff]

def restoreReadCuts (q : I→Option ℝ) (x : I→ℝ) : Prop := ∀ i,restoreReadCut (q i) (x i)

omit [Fintype I] [DecidableEq I] in
theorem restore_read_cuts_joint (r s : I→Option ℝ) (x : I→ℝ) :
    restoreReadCuts (fun i=>restoreJoinCut (r i) (s i)) x ↔
      restoreReadCuts r x ∧ restoreReadCuts s x := by
  unfold restoreReadCuts
  simp_rw [restore_read_join_cut]
  exact forall_and

def restoreCutLaw (ν : Measure ℝ) (r : Option ℝ) : ℝ :=
  match r with
  | none => 1
  | some t => offLifetimeTail ν t

omit [DecidableEq I] in
theorem restore_read_cuts_integral (ν : I→Measure ℝ) [∀ i,IsProbabilityMeasure (ν i)]
    (r : I→Option ℝ) :
    (∫ x,restoreRealBit (restoreReadCuts r x) ∂(Measure.pi ν)) =
      ∏ i,restoreCutLaw (ν i) (r i) := by
  let box (i : I) : Set ℝ := match r i with | none=>univ | some s=>Ioi s
  have hBox (i : I) : MeasurableSet (box i) := by
    unfold box
    split
    · exact MeasurableSet.univ
    · exact measurableSet_Ioi
  have hEq : (fun x=>restoreRealBit (restoreReadCuts r x)) =
      (Set.univ.pi box).indicator (fun _=>(1:ℝ)) := by
    funext x
    have hh : restoreReadCuts r x ↔ x∈Set.univ.pi box := by
      unfold restoreReadCuts
      rw [Set.mem_univ_pi]
      apply forall_congr'
      intro i
      cases h : r i <;> simp [box,restoreReadCut,h]
    rw [hh]
    by_cases h : x∈Set.univ.pi box <;> simp [restoreRealBit,h]
  rw [hEq,MeasureTheory.integral_indicator (MeasurableSet.univ_pi hBox),setIntegral_const,smul_eq_mul,mul_one]
  change ((Measure.pi ν) (Set.univ.pi box)).toReal=_
  rw [Measure.pi_pi,ENNReal.toReal_prod]
  refine prod_congr rfl fun i _=>?_
  cases h : r i <;> simp [box,restoreCutLaw,offLifetimeTail,h]

theorem restore_product_bits_is_threshold (J : Finset I) (x : I→ℝ) (u : ℝ) :
    (∏ i∈J,restoreRealBit (u<x i)) =
      restoreRealBit (restoreReadCuts (fun i=>if i∈J then some u else none) x) := by
  have h : restoreReadCuts (fun i=>if i∈J then some u else none) x ↔ ∀ i∈J,u<x i := by
    constructor
    · intro h i hi
      have hh := h i
      simpa only [ite_eq_left hi,restoreReadCut] using hh
    · intro h i
      by_cases hi : i∈J <;> simp [restoreReadCut,hi,h]
  rw [h]
  by_cases hAll : ∀ i∈J,u<x i
  · rw [show (∏ i∈J,restoreRealBit (u<x i))=(∏ _i∈J,(1:ℝ)) from
      prod_congr rfl (fun i hi=>ite_eq_left (hAll i hi))]
    rw [show restoreRealBit (∀ i∈J,u<x i)=1 from ite_eq_left hAll]
    exact prod_const_one
  · rw [show restoreRealBit (∀ i∈J,u<x i)=0 from ite_eq_right hAll]
    push Not at hAll
    obtain ⟨i,hi,hBad⟩ := hAll
    exact prod_eq_zero hi (ite_eq_right (not_lt.mpr hBad))

omit [Fintype I] [DecidableEq I] in
theorem restore_mul_probes_one_event (r s : I→Option ℝ) (x : I→ℝ) :
    restoreRealBit (restoreReadCuts r x)*restoreRealBit (restoreReadCuts s x) =
      restoreRealBit (restoreReadCuts (fun i=>restoreJoinCut (r i) (s i)) x) := by
  rw [restore_read_cuts_joint]
  by_cases hR : restoreReadCuts r x <;> by_cases hS : restoreReadCuts s x <;>
    simp [restoreRealBit,hR,hS]

end
end JSP960.TrueFourCycle
