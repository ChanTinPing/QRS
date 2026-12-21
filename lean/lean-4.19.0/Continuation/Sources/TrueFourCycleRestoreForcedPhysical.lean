module

public import TrueFourCycleRestoreForcedTrace
public import BookJointSurvivalChronologicalScan
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual
open JSP960.BookJointSurvival.Timeline JSP960.BookJointSurvival.InvocationProgram
open JSP960.BookJointSurvival.ChronologicalScan
open scoped Classical

section
variable {V : Type*} [LinearOrder V]

/-- OFF keeps precisely these ordinary types. The test for omitted types is their
    *actual* accepted ON schedule; it is not an independence assertion. -/
def restoreExterior (off : Offer→Bool) (L : List Offer) : List Offer :=
  L.filter (fun T=> !off T)

def restoreForceSafe (off : Offer→Bool) (g : Graph) (L : List Offer)
    (prio : Offer→V) (focus : Finset Edge) (t : V) : Prop :=
  ∀ T ∈ L, off T=true → prio T<t → accepted g L T → ∀ e∈focus, e∉T.edges

theorem restore_mem_exterior (off : Offer→Bool) (L : List Offer) (T : Offer) :
    T ∈ restoreExterior off L ↔ T∈L ∧ off T=false := by
  simp only [restoreExterior,List.mem_filter,Bool.not_eq_true']

/-- Splits the old physical recurrence into the actual force test and the ordinary
    catalogue. The latter still asks about ON child states at the actual mark. -/
theorem restore_physical_focus_recurrence (off : Offer→Bool) (prio : Offer→V)
    (g : Graph) (hg : g.Nodup) (L : List Offer)
    (hSort : L.Pairwise (fun U T=>prio U<prio T)) (focus : Finset Edge)
    (hFocus : ∀ e∈focus,e∈g) (parent : Option Offer) (t : V)
    (hPar : ∀ T,parent=some T → prio T=t) :
    focusAlive g L prio focus t ↔ restoreForceSafe off g L prio focus t ∧
      ∀ T ∈ restoreExterior off L, JSP960.BookJointSurvival.ChronologicalScan.candidate focus parent T → prio T<t →
        ¬focusAlive g L prio (T.edges.toFinset\focus) (prio T) := by
  classical
  constructor
  · intro hAlive
    refine ⟨?_,?_⟩
    · intro T hT _ ht hA e he
      exact ((untouched_iff prio g hg L hSort e t).mp (hAlive e he)).2 T hT ht hA
    · intro T hT hCandidate ht
      exact (focus_recurrence prio g hg L hSort focus hFocus parent t hPar).mp hAlive
        T ((restore_mem_exterior off L T).mp hT).1 hCandidate ht
  · rintro ⟨hForce,hOrdinary⟩ e he
    apply (untouched_iff prio g hg L hSort e t).mpr
    refine ⟨hFocus e he,?_⟩
    intro T hT ht hA hTouch
    cases hOff : off T
    · have hE : T ∈ restoreExterior off L := (restore_mem_exterior off L T).mpr ⟨hT,hOff⟩
      have hP : some T ≠ parent := by
        intro h
        exact (lt_irrefl t) ((hPar T h.symm) ▸ ht)
      apply hOrdinary T hE ⟨hP,e,he,hTouch⟩ ht
      have hEligible := (accepted_iff_before prio g L hSort hT).mp hA
      intro d hd
      have hD : d ∈ T.edges := List.mem_toFinset.mp (mem_sdiff.mp hd).1
      exact eligible_iff_edges.mp hEligible d hD
    · exact hForce T hT hOff ht hA e he hTouch

theorem restore_timedBatch_succeeds {O C : Type*} (F : O→V→List (Action C O)×Bool)
    (c : C) (t : V) (L : List (O×V)) :
    (timedBatch F c t L).2 = true ↔ ∀ x∈L,x.2<t → (F x.1 x.2).2=false := by
  induction L with
  | nil => simp [timedBatch]
  | cons p ps ih =>
    obtain ⟨o,v⟩ := p
    by_cases hv : v<t
    · cases hb : (F o v).2 <;> simp [timedBatch,hv,hb,ih,List.forall_mem_cons]
    · simp [timedBatch,hv,ih,List.forall_mem_cons]

set_option maxHeartbeats 700000 in
/-- Literal ON survival, evaluated through the exterior catalogue with actual scheduled
    internal deletions. Only the existing raw-decreasing exterior cutoff is needed. -/
theorem restore_forced_timed_is_ON {O C : Type*} {g : Graph} (off : Offer→Bool)
    (L : List Offer) (P : Presentation O C g (restoreExterior off L))
    (hg : g.Nodup) (prio : Offer→V) (hs : L.Pairwise (fun U T=>prio U<prio T))
    (fuel : ℕ) (c : C) (t : V)
    (hNo : ¬RawReach (prio ∘ P.kind) P.catalog P.next fuel c t)
    (hPar : ∀ T,(P.data c).parent=some T → prio T=t) :
    let ok := fun d u=>decide (restoreForceSafe off g L prio (P.data d).focus u)
    (restoreForcedTimed ok (prio ∘ P.kind) P.catalog P.next fuel c t).2=true ↔
      focusAlive g L prio (P.data c).focus t := by
  classical
  let ok (d : C) (u : V) := decide (restoreForceSafe off g L prio (P.data d).focus u)
  change (restoreForcedTimed ok (prio ∘ P.kind) P.catalog P.next fuel c t).2=true ↔ _
  induction fuel generalizing c t with
  | zero => exact (hNo trivial).elim
  | succ k ih =>
    rw [restore_physical_focus_recurrence off prio g hg L hs _ (P.focusInHost c) _ _ hPar]
    by_cases hSafe : restoreForceSafe off g L prio (P.data c).focus t
    · have hOk : ok c t=true := decide_eq_true hSafe
      simp only [restoreForcedTimed,hOk,if_true,Prod.snd,true_and,hSafe]
      rw [restore_timedBatch_succeeds]
      have hChild (o : O) (ho : o ∈ P.catalog c) (ht : prio (P.kind o)<t) :
          (restoreForcedTimed ok (prio ∘ P.kind) P.catalog P.next k
            (P.next o) (prio (P.kind o))).2=false ↔
            ¬focusAlive g L prio ((P.kind o).edges.toFinset\(P.data c).focus) (prio (P.kind o)) := by
        have hp : ∀ T,(P.data (P.next o)).parent=some T → prio T=prio (P.kind o) := by
          intro T hT
          rw [P.childParent c o ho] at hT
          exact congrArg prio (Option.some.inj hT).symm
        have h := ih (P.next o) (prio (P.kind o)) (fun hh=>hNo ⟨o,ho,ht,hh⟩) hp
        rw [P.childFocus c o ho] at h
        simpa only [←Bool.eq_false_iff] using h.not
      constructor
      · intro h T hT hC ht
        obtain ⟨o,ho,rfl⟩ := P.complete c T hT hC
        have hM : (o,prio (P.kind o)) ∈ ordered (prio ∘ P.kind) (P.catalog c) := by
          unfold ordered
          exact (List.mergeSort_perm _ _).mem_iff.mpr
            (List.mem_map.mpr ⟨o,ho,rfl⟩)
        exact (hChild o ho ht).mp (h (o,prio (P.kind o)) hM ht)
      · intro h x hx ht
        have hxC := fst_mem_of_ordered hx
        have hVal : x.2=prio (P.kind x.1) := ordered_mem_value (prio ∘ P.kind) _ x hx
        rw [hVal] at ht ⊢
        obtain ⟨hT,hC⟩ := P.sound c x.1 hxC
        exact (hChild x.1 hxC ht).mpr (h (P.kind x.1) hT hC ht)
    · have hOk : ok c t=false := decide_eq_false hSafe
      simp only [restoreForcedTimed,hOk,Bool.false_eq_true,if_false,Prod.snd,hSafe,false_and]

end
end JSP960.TrueFourCycle
