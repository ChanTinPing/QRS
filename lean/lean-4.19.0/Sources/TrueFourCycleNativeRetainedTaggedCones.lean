module

public import TrueFourCycleNativeTaggedLatePayment
public import TrueFourCycleNativeConcretePaidOffcore
@[expose] public section

/-! Private rows from different attachment tags are already
independent even if their raw words coincide. Within one attachment,
only the onward terminal words are cut; the ordinary side cones
then have the exact disjoint geometric ownership. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.CompetitionCones JSP960.BookSingleSurvival.CompetitionConditioning
open JSP960.BookSingleSurvival.PreparedCalibration
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open Set MeasureTheory
open scoped List ENNReal BigOperators
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {R : Type*} {g : Graph} {os : List Offer} {B : ℕ}

set_option maxHeartbeats 2100000 in
theorem tagged_retained_candidate_cones_disjoint
    {I J : Type*} (owner : I→J) (c : J→Call R g os B)
    (terminal : R→Set (List (OfferType os))) (a : I→Address R g os B)
    (hCat : ∀ i,a i∈retainedSideCatalog (terminal (c (owner i)).root) (c (owner i)))
    (hInj : ∀ i j,owner i=owner j→a i=a j→i=j)
    (hTerm : ∀ j,∃ w∈terminal (c j).root,callStem (c j)<+:w)
    (hSame : ∀ i j,i≠j→(c i).root=(c j).root→callStem (c i)=callStem (c j)→
      Disjoint (trueSideChoices (retainedSideCatalog (terminal (c i).root)) (c i))
        (trueSideChoices (retainedSideCatalog (terminal (c j).root)) (c j))) :
    Pairwise (fun i j=>Disjoint (Cone (a i)) (Cone (a j))) := by
  have hCaller (i : I) : (a i).1=c (owner i) :=
    (catalog_mem.mp (retainedSideCatalog_subset _ _ (hCat i))).1
  have hSide (i : I) : (a i).2∈trueSideChoices
      (retainedSideCatalog (terminal (c (owner i)).root)) (c (owner i)) := by
    change (c (owner i),(a i).2)∈retainedSideCatalog (terminal (c (owner i)).root) (c (owner i))
    have ha : ((a i).1,(a i).2)∈retainedSideCatalog (terminal (c (owner i)).root) (c (owner i)) := by
      simpa only [Prod.eta] using hCat i
    simpa only [hCaller] using ha
  intro i j hne
  by_cases h : owner i=owner j
  · have hh : (a i).2≠(a j).2 := by
      intro he
      exact hne (hInj i j h (Prod.ext ((hCaller i).trans ((congrArg c h).trans (hCaller j).symm)) he))
    apply two_competitors_disjoint (pre:=callStem (c (owner i))) (tail:=[]) (extra:=[])
      _ _ (a i).2 (a j).2
    · unfold word callStem; rw [hCaller]
    · unfold word callStem; rw [hCaller,←h]
    · exact hh
  · rw [Set.disjoint_left]
    intro q hi hj
    have hTag : (c (owner i)).root=(c (owner j)).root := by
      exact (congrArg Call.root (hCaller i)).symm.trans
        (hi.1.symm.trans (hj.1.trans (congrArg Call.root (hCaller j))))
    have hW (i : I) (hI : q∈Cone (a i)) :
        word q∈SideWordCone (callStem (c (owner i)))
          (trueSideChoices (retainedSideCatalog (terminal (c (owner i)).root)) (c (owner i))) := by
      refine ⟨(a i).2,hSide i,?_⟩
      simpa only [word,callStem,hCaller] using hI.2
    have hDis : Disjoint
        (SideWordCone (callStem (c (owner i)))
          (trueSideChoices (retainedSideCatalog (terminal (c (owner i)).root)) (c (owner i))))
        (SideWordCone (callStem (c (owner j)))
          (trueSideChoices (retainedSideCatalog (terminal (c (owner j)).root)) (c (owner j)))) := by
      have hTermJ : ∃ w∈terminal (c (owner i)).root,callStem (c (owner j))<+:w :=
        hTag.symm ▸ hTerm (owner j)
      have hTermI : ∃ w∈terminal (c (owner j)).root,callStem (c (owner i))<+:w :=
        hTag ▸ hTerm (owner i)
      rcases lt_trichotomy (callStem (c (owner i))).length (callStem (c (owner j))).length with hL|hEq|hR
      · exact side_word_cones_disjoint_shorter hL (fun a ha=>retainedSideCatalog_avoids_retained_stem hTermJ ha)
      · exact side_word_cones_disjoint_of_equal_length hEq (hSame _ _ h hTag)
      · exact (side_word_cones_disjoint_shorter hR
          (fun a ha=>retainedSideCatalog_avoids_retained_stem hTermI ha)).symm
    exact Set.disjoint_left.mp hDis (hW i hi) (hW j hj)

theorem tagged_retained_candidate_avoids_own_pinned_clock
    (terminal : R→Set (List (OfferType os))) (c : Call R g os B)
    (a p : Address R g os B) (ha : a∈retainedSideCatalog (terminal c.root) c)
    (hp : addressGateWord p∈terminal p.1.root) : p∉Cone a := by
  intro h
  have hEq := (catalog_mem.mp (retainedSideCatalog_subset _ _ ha)).1
  have hT : p.1.root=c.root := h.1.trans (congrArg Call.root hEq)
  exact retained_pinned_gate_outside_candidate ha (hT ▸ hp) h

end
end JSP960.TrueFourCycle

