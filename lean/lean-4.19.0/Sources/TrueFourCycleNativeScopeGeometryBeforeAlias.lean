module

public import TrueFourCycleNativeNoAliasCleanProgram
@[expose] public section

/-! With the predictable lane coordinates, a clock-owner conflict
cannot beat the genuine geometry diagnostic. The attempted
owner-conflicting read would itself belong to a clean available
prefix, contradicting canonical raw/logical identity. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open AnnotatedProgram
open scoped List
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Q E V A : Type*}

theorem AnnotatedProgram.markerGuard_run_is_prefix
    (P : AnnotatedProgram Q V E A) (guard : List E→E→Bool) (get : Q→V) (pre : List E) :
    ((P.stopAtMarkerGuard guard pre).run get).1<+:(P.run get).1 := by
  induction P generalizing pre with
  | stop _ => simp [stopAtMarkerGuard,run]
  | emit e P ih =>
    cases hg : guard pre e
    · simpa only [stopAtMarkerGuard,hg,if_false,Bool.false_eq_true,run,List.prefix_cons_inj] using ih (pre++[e])
    · simp [stopAtMarkerGuard,hg,run]
  | ask q e P ih =>
    cases hg : guard pre e
    · simpa only [stopAtMarkerGuard,hg,if_false,Bool.false_eq_true,run,List.prefix_cons_inj] using ih (get q) (pre++[e])
    · simp [stopAtMarkerGuard,hg,run]

def sequenceGuard (good : List E→Prop) [DecidablePred good] (pre : List E) (e : E) : Bool :=
  decide (¬good (pre++[e]))

theorem AnnotatedProgram.markerGuard_all_available_prefixes_good
    (P : AnnotatedProgram Q V E A) (good : List E→Prop) [DecidablePred good]
    (get : Q→V) (pre : List E) (hStart : good pre)
    {xs : List E} (hPref : xs<+:((P.stopAtMarkerGuard (sequenceGuard good) pre).run get).1) :
    good (pre++xs) := by
  induction P generalizing pre xs with
  | stop _ =>
    have hx : xs=[] := by simpa [stopAtMarkerGuard,run] using hPref
    simpa [hx] using hStart
  | emit e P ih =>
    by_cases h : good (pre++[e])
    · cases xs with
      | nil => simpa using hStart
      | cons x xs =>
        simp only [sequenceGuard,stopAtMarkerGuard,h,not_true_eq_false,decide_false,if_false,
          Bool.false_eq_true,run,List.cons_prefix_cons] at hPref
        obtain ⟨he,hp⟩ := hPref
        subst x
        simpa only [List.append_assoc,List.singleton_append] using ih (pre++[e]) h hp
    · have hx : xs=[] := by simpa [stopAtMarkerGuard,sequenceGuard,h,run] using hPref
      simpa [hx] using hStart
  | ask q e P ih =>
    by_cases h : good (pre++[e])
    · cases xs with
      | nil => simpa using hStart
      | cons x xs =>
        simp only [sequenceGuard,stopAtMarkerGuard,h,not_true_eq_false,decide_false,if_false,
          Bool.false_eq_true,run,List.cons_prefix_cons] at hPref
        obtain ⟨he,hp⟩ := hPref
        subst x
        simpa only [List.append_assoc,List.singleton_append] using ih (get q) (pre++[e]) h hp
    · have hx : xs=[] := by simpa [stopAtMarkerGuard,sequenceGuard,h,run] using hPref
      simpa [hx] using hStart

theorem AnnotatedProgram.AllAsks.markerGuard
    {P : AnnotatedProgram Q V E A} {ok : Q→E→Prop} (h : AllAsks ok P)
    (guard : List E→E→Bool) (pre : List E) :
    AllAsks ok (P.stopAtMarkerGuard guard pre) := by
  induction P generalizing pre with
  | stop => trivial
  | emit e P ih =>
    cases hg : guard pre e
    · simpa only [stopAtMarkerGuard,hg,if_false,Bool.false_eq_true,AllAsks] using ih h (pre++[e])
    · simp [stopAtMarkerGuard,hg,AllAsks]
  | ask q e P ih =>
    cases hg : guard pre e
    · simp only [stopAtMarkerGuard,hg,if_false,Bool.false_eq_true,AllAsks]
      exact ⟨h.1,fun v=>ih v (h.2 v) (pre++[e])⟩
    · simp [stopAtMarkerGuard,hg,AllAsks]

variable {Root Rep : Type*} {g : Graph} {os : List Offer} {B : ℕ}
local instance (ban : Finset Offer) : DecidableEq (ScopeKeys g os B ban Rep) := Classical.decEq _
local instance : DecidableEq (RealKeys os Rep) := Classical.decEq _

set_option maxHeartbeats 3000000 in
theorem actual_scoped_owner_cannot_stop_before_geometry
    (hinit : ∀ T∈os,Eligible g T)
    (seed : Finset Edge) (seen : Finset ℕ) (ban : Finset Offer) (D : ℕ)
    (Js : List (PhysicalTimedStage (Call Root g os B) Rep))
    (hLen : 0<B)
    (hRoot : ∀ J∈Js,(physicalCall J.root).focus⊆seed)
    (hWord : ∀ J∈Js,J.root.history.back=[] ∧ J.root.parent=none)
    (hCap : ∀ J∈Js,D+J.root.history.back.length≤B)
    (hCanon : ∀ e∈g.toFinset,e.1<e.2) (hAll : within seen g.toFinset=seed)
    (hBan : ∀ T∈os,T∈ban↔faceEdges T⊆seed)
    (x : ScopeKeys g os B ban Rep→ℝ) :
    let P := actualPresentation Root g os B hinit
    let U := scopedTimedHistory seed ban D Js
    let good := fun xs=>extraSnapshot P seed seen xs=∅
    let V := U.stopAtMarkerGuard (sequenceGuard good) []
    ∀ p q d e,((V.stopWithMarkers (scopedReplayClockPhysical ban) (fun _=>none)).run x).2 ≠
      .inr ((p,d),(q,e)) := by
  classical
  intro P U good V p q d e he
  let S := V.stopWithMarkers (scopedReplayClockPhysical ban) (fun _=>none)
  let xs := (S.run x).1++[e]
  have hXS : xs<+:(V.run x).1 :=
    stopped_marker_alias_next (scopedReplayClockPhysical ban) x (fun _=>none) V p q d e he
  have hHon := stopped_alias_markers_honest (scopedReplayClockPhysical ban) x (fun _=>none) V
    ((scopedTimedHistory_allAsks seed ban D Js).markerGuard (sequenceGuard good) [])
    (by simp) p q d e he
  have hOld := first_marker_alias_is_old (scopedReplayClockPhysical ban) x V p q d e he
  have hClean0 : good [] := by
    simp [good,extraSnapshot,timelineVisits,advance,hAll,firstIntroductions,listedBirthEdges]
  have hCl : good xs := by
    simpa only [List.nil_append] using
      U.markerGuard_all_available_prefixes_good good x [] hClean0 hXS
  have hPref : xs<+:(U.run x).1 := hXS.trans (U.markerGuard_run_is_prefix (sequenceGuard good) x [])
  have hEq := actual_scoped_clean_prefix_no_alias hinit seed seen ban D Js hLen hRoot hWord hCap
    hCanon hAll hBan x hPref hCl p q (List.mem_append_left _ hOld.2.2)
    (List.mem_append_right _ List.mem_cons_self) hHon.1 hHon.2 hOld.1
  exact hOld.2.1 hEq

end
end JSP960.TrueFourCycle

