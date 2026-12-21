module

public import TrueFourCycleNativeConnectedPhysicalBraces
public import TrueFourCycleMarkedBraceSupport
public import BookJointSurvivalEarlierBlock
public import BookJointSurvivalReset
@[expose] public section

/-! The second two-active contribution can use three distinct seed
edges without introducing a third active path or an extra tape. Use
the missing seed edge at horizon zero as passive slot, and retain the
conditional mean of that edge as a scalar outside the fibre integral. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookJointSurvival.Timeline JSP960.BookJointSurvival.InvocationProgram
open JSP960.BookPrivateCavity MeasureTheory Set
open JSP960.BookSingleSurvival.Catalog
open scoped BigOperators
noncomputable section

theorem physical_root_at_zero_of_positive {d : ℕ} {S : Finset Offer}
    (lab : Fin d ≃ S) (g : Graph) (e : Edge) (he : e∈g)
    (x : Fin d→ℝ) (hx : ∀ i,0<x i) :
    physicalRootFunction lab g e 0 x=1 := by
  classical
  let c := rosterClock S (fun u=>x (lab.symm u))
  have hN (U : Offer) (hu : U∈S.toList) : 0<c U := by
    have hu' : U∈S := Finset.mem_toList.mp hu
    simpa [c,rosterClock,hu'] using hx (lab.symm ⟨U,hu'⟩)
  have hL : openedOrder S.toList c 0=[] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro U hU
    obtain ⟨hu,ht⟩ := (mem_openedOrder S.toList c 0 U).mp hU
    exact (not_le_of_gt (hN U hu)) ht
  change offSurvival S.toList c g e 0=1
  simp [offSurvival,hL,scan,pind,he]

theorem active_passive_replace_repeat_of_neutral_hybrids {d : ℕ}
    (i : Fin d) (F G H : (Fin d→ℝ)→ℝ) (x : RawTwoTape d)
    (hG : ∀ y,G y*G y=G y)
    (h₀ : H (hybrid x i.val)=1) (h₁ : H (hybrid x (i.val+1))=1) :
    activePassiveBrace i F G G x=activePassiveBrace i F G H x := by
  rw [repeat_boolean_passive_brace i F G x hG]
  have hl : pivotDiff i H x=0 := by unfold pivotDiff; rw [h₀,h₁,sub_self]
  unfold activePassiveBrace
  simp only [h₁,hl,mul_one,mul_zero,add_zero]

theorem physical_repeat_passive_equals_neutral_closure
    {d : ℕ} {os : List Offer} (lab : Fin d ≃ OfferType os)
    (g : Graph) (a b c : Edge) (ha : a∈g) (s t : ℝ) (i : Fin d) :
    let ν : Measure (OfferType os×Fin 2→ℝ) := PriorityClockLaw.clockMeasure clockMeasure
    let F := physicalRootFunction lab g b s
    let G := physicalRootFunction lab g c t
    let H := physicalRootFunction lab g a 0
    (∫ x,activePassiveBrace i F G G (braceTape lab x) ∂ν) =
      ∫ x,activePassiveBrace i F G H (braceTape lab x) ∂ν := by
  intro ν F G H
  apply integral_congr_ae
  filter_upwards [iid_clock_coordinates_unit (I:=OfferType os×Fin 2)] with x hx
  have hG (y : Fin d→ℝ) : G y*G y=G y := by
    rcases physicalRootFunction_is_bit lab g c t y with h|h <;>
      change G y=_ at h <;> rw [h] <;> norm_num
  have hN (j : ℕ) (k : Fin d) : 0<hybrid (braceTape lab x) j k := by
    unfold hybrid braceTape
    exact (hx _).1
  apply active_passive_replace_repeat_of_neutral_hybrids i F G H (braceTape lab x) hG
  · exact physical_root_at_zero_of_positive lab g a ha _ (hN _)
  · exact physical_root_at_zero_of_positive lab g a ha _ (hN _)

theorem rootTripleConnected_eq_three_distinct_clock_braces
    {d : ℕ} {os : List Offer} (lab : Fin d ≃ OfferType os)
    (g : Graph) (e : Fin 3→Edge) (t : Fin 3→ℝ) (he : e 0∈g) :
    let F (j : Fin 3) := physicalRootFunction lab g (e j) (t j)
    let Z := physicalRootFunction lab g (e 0) 0
    let ν : Measure (OfferType os×Fin 2→ℝ) := PriorityClockLaw.clockMeasure clockMeasure
    rootTripleConnected clockMeasure (F 0) (F 1) (F 2) =
      (1/2:ℝ)*(∑ i : Fin d,
        ((∫ x,activePassiveBrace i (F 0) (F 1) (F 2) (braceTape lab x) ∂ν)
        + (rootMean clockMeasure (F 0)) *
          (∫ x,activePassiveBrace i (F 1) (F 2) Z (braceTape lab x) ∂ν))) := by
  intro F Z ν
  rw [rootTripleConnected_eq_two_physical_braces lab g e t]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have hClose : (∫ x,activePassiveBrace i (F 1) (F 2) (F 2) (braceTape lab x) ∂ν) =
      ∫ x,activePassiveBrace i (F 1) (F 2) Z (braceTape lab x) ∂ν :=
    physical_repeat_passive_equals_neutral_closure lab g (e 0) (e 1) (e 2) he (t 1) (t 2) i
  exact congrArg (fun v => (∫ x,activePassiveBrace i (F 0) (F 1) (F 2) (braceTape lab x) ∂ν) +
     rootMean clockMeasure (F 0)*v) hClose

/-- For both the raw and effective scanner, zero horizon means no
invocation, not no eager read. -/
theorem nonnegative_timed_zero_horizon {O C : Type*}
    (x : O→ℝ) (cat : C→List O) (next : O→C) (q : ℕ) (c : C)
    (hx : ∀ o∈cat c,0≤x o) :
    (timed x cat next q c 0).2=true ∧ invocations (timed x cat next q c 0).1=[] := by
  cases q with
  | zero => exact ⟨rfl,rfl⟩
  | succ q =>
    have hB : timedBatch (fun o u=>timed x cat next q (next o) u) c 0 (ordered x (cat c))=([],true) :=
      timedBatch_nil_of_no_before _ _ _ _ (fun z hz=>by
        rw [ordered_mem_value x (cat c) z hz]
        exact hx _ (fst_mem_of_ordered hz))
    simp [timed,hB]

end
end JSP960.TrueFourCycle
