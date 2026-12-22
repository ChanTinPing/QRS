module

public import TrueFourCycleNativeDisjointAttachmentReads
public import TrueFourCycleNativeUniqueCoreGateStep
public import BookJointSurvivalPrune
@[expose] public section

/-! Scrub a genuinely successful core caller by deleting the named
gates. The resulting gate-free **action** word is a sublist of
the literal true successful query, not just a submultiset of
its type labels. Each retained outside child is captured inside
that query and has no core reads. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline InvocationProgram
open scoped List
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

theorem successful_timedBatch_filtered_subword
    {O C V : Type*} [LinearOrder V] (R S : O→V→List (Action C O)×Bool)
    (c : C) (t : V) (ls : List (O×V)) (keep : O→Bool)
    (hPass : (timedBatch R c t ls).2=true)
    (hChild : ∀ z∈ls,z.2<t → keep z.1=true → S z.1 z.2=R z.1 z.2) :
    (timedBatch S c t (ls.filter (fun z=>keep z.1))).1 <+ (timedBatch R c t ls).1 ∧
    (timedBatch S c t (ls.filter (fun z=>keep z.1))).2=true := by
  induction ls with
  | nil => exact ⟨List.Sublist.slnil,rfl⟩
  | cons z zs ih =>
    obtain ⟨o,w⟩ := z
    by_cases hw : w<t
    · have hR : (R o w).2=false := (timedBatch_bit_iff_all_eligible_rejected _ _ _ _).mp
        hPass (o,w) List.mem_cons_self hw
      have hp : (timedBatch R c t zs).2=true := by
        simpa only [timedBatch,hw,ite_true,hR,Bool.false_eq_true,ite_false] using hPass
      obtain ⟨hSub,hS⟩ := ih hp (fun z hz=>hChild z (List.mem_cons_of_mem _ hz))
      cases hK : keep o
      · simp only [List.filter_cons,hK,Bool.false_eq_true,ite_false,timedBatch,hw,ite_true,hR]
        exact ⟨(hSub.trans (List.sublist_append_right _ _)).cons _,hS⟩
      · have hh := hChild (o,w) List.mem_cons_self hw hK
        change S o w=R o w at hh
        simp only [List.filter_cons,hK,ite_true,timedBatch,hw,hh,hR,Bool.false_eq_true,ite_false]
        exact ⟨(hSub.append_left _).cons_cons _,hS⟩
    · have hp : (timedBatch R c t zs).2=true := by simpa only [timedBatch,hw,ite_false] using hPass
      have hTail := ih hp (fun q hq=>hChild q (List.mem_cons_of_mem _ hq))
      cases hK : keep o <;> simpa only [List.filter_cons,hK,Bool.false_eq_true,ite_false,ite_true,timedBatch,hw] using hTail

set_option maxHeartbeats 2000000 in
theorem actual_clean_successful_core_trim_is_captured_subword
    {Root : Type*} {g : Graph} {os : List Offer} {B : ℕ}
    (hinit : ∀ T∈os,Eligible g T)
    (seen : Finset ℕ) (seed : Finset Edge)
    (full : List (Action (Call Root g os B) (Address Root g os B)))
    (roots : Set (Call Root g os B))
    (hCh : Chronology (actualPresentation Root g os B hinit) seen full)
    (hCa : Causal (actualPresentation Root g os B hinit).next (roots,∅) full)
    (hCanon : ∀ e∈g.toFinset,e.1<e.2) (hAll : within seen g.toFinset=seed)
    (hR : ∀ c∈roots,(physicalCall c).focus⊆seed)
    (hZero : extraSnapshot (actualPresentation Root g os B hinit) seed seen full=∅)
    (p : OfferType os→ℝ) (hp : Function.Injective p)
    (ban : Finset Offer) (hBan : ∀ T∈os,T∈ban ↔ faceEdges T⊆seed)
    (hBanInternal : ∀ T∈ban,faceEdges T⊆seed)
    (k : ℕ) (t : ℝ) (c : Call Root g os B)
    (hBlock : (timed (fun a=>p a.2) catalog nextCall (k+1) c t).1⊆full)
    (hPass : (timed (fun a=>p a.2) catalog nextCall (k+1) c t).2=true) :
    let keep := timed (fun a=>p a.2) (trimCatalog ban) nextCall (k+1) c t
    keep.1 <+ (timed (fun a=>p a.2) catalog nextCall (k+1) c t).1 ∧ keep.2=true := by
  classical
  intro keep
  let P := actualPresentation Root g os B hinit
  let O := Address Root g os B
  let get (a : O) := p a.2
  let ok (a : O) := decide (a.2.val∉ban)
  let R (a : O) (w : ℝ) := timed get catalog nextCall k (nextCall a) w
  let S (a : O) (w : ℝ) := timed get (trimCatalog ban) nextCall k (nextCall a) w
  let ord := ordered get (catalog c)
  have hLocal (d : Call Root g os B) (a : O) (ha : a∈catalog d) (b : O) (hb : b∈catalog d)
      (he : get a=get b) : a=b :=
    Prod.ext ((catalog_mem.mp ha).1.trans (catalog_mem.mp hb).1.symm) (hp he)
  have hHost (T : Offer) (hT : T∈os) : faceEdges T⊆g.toFinset :=
    fun e he=>List.mem_toFinset.mpr ((eligible_iff_edges.mp (hinit T hT)) e (mem_faceEdges.mp he))
  have hpure := preplanted_clean_caller_core_or_outside P hHost hCh hCa hCanon hAll hR
    os.toFinset (fun T hT=>List.mem_toFinset.mpr hT) hZero
  have hChild (z : O×ℝ) (hz : z∈ord) (ht : z.2<t) (hb : ok z.1=true) :
      S z.1 z.2=R z.1 z.2 := by
    have ho := fst_mem_of_ordered hz
    have hv := ordered_mem_value get (catalog c) z hz
    have hVisit := timedBatch_reaches_selected_if_reached_earlier_reject R c t ord z.1 z.2
      (by simpa only [Prod.eta] using hz) ht (physical_catalog_priorities_strict p hp c)
      (fun a ha hs _=>(timedBatch_bit_iff_all_eligible_rejected _ _ _ _).mp hPass a ha (hs.trans ht))
    have hInv : Action.invoke c z.1∈full := hBlock
      (List.mem_append_right _ (hVisit.subset List.mem_cons_self))
    have hSub : (R z.1 z.2).1⊆full := fun a ha=>hBlock
      (List.mem_append_right _ (hVisit.subset (List.mem_cons_of_mem _ ha)))
    have hOff : ¬faceEdges z.1.2.val⊆seed := fun hS=>(of_decide_eq_true hb)
      ((hBan _ (List.mem_toFinset.mp z.1.2.property)).mpr hS)
    let outside (d : Call Root g os B) := ∀ e∈(physicalCall d).focus,e∉seed
    have hRoot : outside (nextCall z.1) := hpure.2.2.2.1 c z.1 hInv hOff
    have hCaus : Causal P.next ({nextCall z.1},∅) (R z.1 z.2).1 := timed_causal _ _ _ _ _ _ _ rfl
    obtain ⟨hRead,hInvoke⟩ := hCaus.good_callers (G:=outside)
      (⟨fun d hd=>hd.symm ▸ hRoot,by simp⟩ : ReadyGood outside ({nextCall z.1},∅))
      (fun d a ha hO=>hpure.2.2.1 d a (hSub ha) hO)
    have hSafe (d : Call Root g os B) (a : O) (ha : Action.invoke d a∈(R z.1 z.2).1) : ok a=true := by
      apply decide_eq_true
      intro hO
      have hCat := (hCh.invoked_face_known P (hSub ha)).1
      obtain ⟨e,he,heF⟩ := (P.sound d a hCat).2.2
      exact hInvoke d a ha e he (hBanInternal _ hO (mem_faceEdges.mpr heF))
    have hAllKept : ((R z.1 z.2).1.filter (retainAction (fun _=>ok)))=(R z.1 z.2).1 := by
      apply List.filter_eq_self.mpr
      intro a ha
      cases a with
      | invoke _ _ => rfl
      | read d a =>
        apply decide_eq_true
        intro hO
        exact hpure.2.2.2.2 d a (hSub ha) (hRead d a ha) (hBanInternal _ hO)
    have hEq := timed_prune_of_keep_invoked get catalog nextCall (fun _=>ok) hLocal k
      (nextCall z.1) z.2 hSafe
    change S z.1 z.2 = (_, (R z.1 z.2).2) at hEq
    rw [hAllKept] at hEq
    exact hEq
  obtain ⟨hSub,hSuc⟩ := successful_timedBatch_filtered_subword R S c t ord ok hPass hChild
  have hOrd : ordered get (trimCatalog ban c)=ord.filter (fun z=>ok z.1) :=
    ordered_filter_of_local_inj get (catalog c) ok (hLocal c)
  change ((trimCatalog ban c).map (Action.read c)++
        (timedBatch S c t (ordered get (trimCatalog ban c))).1) <+
      ((catalog c).map (Action.read c)++(timedBatch R c t ord).1) ∧
      (timedBatch S c t (ordered get (trimCatalog ban c))).2=true
  rw [hOrd]
  exact ⟨(List.filter_sublist.map (Action.read c)).append hSub,hSuc⟩

end
end JSP960.TrueFourCycle

