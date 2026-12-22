module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.GCongr
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset
open scoped BigOperators Classical
noncomputable section

/-- Separate an exact common-field length rectangle from the literal
short roster before using the unrestricted signed long operator.
Repeated labels and extra chords are charged only in the retained
long phase head. The physical short head is kept on its own roster. -/
theorem effective_proxy_signed_roster_partition {X : Type*}
    (S short : Finset X) (hShort : short⊆S)
    (simple induced : X→Prop) (f : X→ℝ) :
    let good := fun x=>simple x∧induced x
    let L := S\short
    (∑ x∈S.filter good,f x) =
      ((∑ x∈S,f x)-(∑ x∈short,f x))+
        (∑ x∈short.filter good,f x)-
        (∑ x∈L.filter (fun x=>¬simple x),f x)-
        (∑ x∈L.filter (fun x=>simple x∧¬induced x),f x) := by
  intro good L
  have hDisj : Disjoint short L := disjoint_sdiff
  have hS : short∪L=S := union_sdiff_of_subset hShort
  have hGood : (S.filter good)=short.filter good∪L.filter good := by
    rw [←hS,filter_union]
  have hGDisj : Disjoint (short.filter good) (L.filter good) :=
    hDisj.mono (filter_subset _ _) (filter_subset _ _)
  rw [hGood,sum_union hGDisj,←hS,sum_union hDisj]
  have hSimple : (∑ x∈L.filter simple,f x)+(∑ x∈L.filter (fun x=>¬simple x),f x)=
      ∑ x∈L,f x := sum_filter_add_sum_filter_not _ _ _
  have hInd : (∑ x∈L.filter good,f x)+(∑ x∈L.filter (fun x=>simple x∧¬induced x),f x)=
      ∑ x∈L.filter simple,f x := by
    have h := sum_filter_add_sum_filter_not (L.filter simple) induced f
    simpa only [good,filter_filter,and_comm] using h
  linarith only [hSimple,hInd]

theorem effective_proxy_signed_roster_partition_abs {X : Type*}
    (S short : Finset X) (hShort : short⊆S)
    (simple induced : X→Prop) (f : X→ℝ) (A : ℝ) :
    let good := fun x=>simple x∧induced x
    let L := S\short
    |∑ x∈S.filter good,f x| ≤
      |A-(∑ x∈short,f x)|+|(∑ x∈S,f x)-A|+
        (∑ x∈short.filter good,|f x|)+
        (∑ x∈L.filter (fun x=>¬simple x),|f x|)+
        (∑ x∈L.filter (fun x=>simple x∧¬induced x),|f x|) := by
  intro good L
  rw [effective_proxy_signed_roster_partition S short hShort simple induced f]
  have h :
      (∑ x∈S,f x)-(∑ x∈short,f x)=
        (A-(∑ x∈short,f x))+((∑ x∈S,f x)-A) := by ring
  rw [h]
  calc
    _ ≤ |A-(∑ x∈short,f x)|+|(∑ x∈S,f x)-A|+
          |∑ x∈short.filter good,f x|+
          |∑ x∈L.filter (fun x=>¬simple x),f x|+
          |∑ x∈L.filter (fun x=>simple x∧¬induced x),f x| := by
      refine (abs_sub _ _).trans (add_le_add_left ?_ _)
      refine (abs_sub _ _).trans (add_le_add_left ?_ _)
      exact (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
    _ ≤ _ := by gcongr <;> exact Finset.abs_sum_le_sum_abs _ _

#print axioms effective_proxy_signed_roster_partition
#print axioms effective_proxy_signed_roster_partition_abs
end
end JSP960.TrueFourCycle
