module

public import BookSingleSurvivalVisitUnique
public import BookSingleSurvivalSeedAndAncestors
public import BookSingleSurvivalOwnerLedger
@[expose] public section

/-!
# Actual occurrence tapes: regular focuses and earlier entry support

This module uses the complete eager log, not only the candidates retained
after looking at their raw times. Every event can be charged either to its
initial root or to a unique earlier entry of its parent call.
-/
namespace JSP960.BookSingleSurvival.TapeSupport

open TerminalInvariants RemovalProcess Catalog Eager Visits VisitUnique SeedAndAncestors
open JSP960.BookJointSurvival
open scoped List
universe u v
noncomputable section
variable {Root : Type u} {V : Type v} [LinearOrder V]
variable {g : Graph} {os : List Offer} {L : Nat}

theorem event_catalog_regular (hinit : ∀ T ∈ os, Eligible g T)
    (c : Call Root g os L) (hr : Regular (physicalCall c))
    (fuel : Nat) (t : V) (get : Address Root g os L → V)
    (e : Event (Address Root g os L)) (he : e ∈ (canonicalVisits c fuel t get).1) :
    e.address ∈ catalog e.address.1 ∧ Regular (physicalCall e.address.1) := by
  induction fuel generalizing c t with
  | zero => simp [canonicalVisits, scannerVisits] at he
  | succ j ih =>
    let ord := ((catalog c).map (fun o => (o, get o))).mergeSort
      (fun x y => decide (x.2 ≤ y.2))
    let call := fun o v => canonicalVisits (nextCall o) j v get
    have hp : e ∈ (catalog c).map Event.read ++ (orderedVisits call t ord).1 := he
    rcases List.mem_append.mp hp with h | h
    · obtain ⟨o, ho, rfl⟩ := List.mem_map.mp h
      have hp := (catalog_mem.mp ho).1
      simpa only [Event.address, hp] using And.intro ho hr
    · obtain ⟨p, hp, _, hb⟩ := orderedVisits_event_origin call t ord e h
      have hperm : ord.Perm ((catalog c).map (fun o => (o, get o))) := List.mergeSort_perm _ _
      obtain ⟨o, ho, rfl⟩ := List.mem_map.mp (hperm.mem_iff.mp hp)
      rcases hb with rfl | ⟨hbelow,_⟩
      · have hp := (catalog_mem.mp ho).1
        simpa only [Event.address, hp] using And.intro ho hr
      · exact ih (nextCall o) (next_regular hinit hr ho) (get o) hbelow

theorem entry_or_root (c : Call Root g os L) (fuel : Nat) (t : V)
    (get : Address Root g os L → V) (e : Event (Address Root g os L))
    (he : e ∈ (canonicalVisits c fuel t get).1) :
    e.address.1 = c ∨ ∃ p : Address Root g os L,
      nextCall p = e.address.1 ∧ [.enter p,e] <+ (canonicalVisits c fuel t get).1 := by
  induction fuel generalizing c t with
  | zero => simp [canonicalVisits, scannerVisits] at he
  | succ j ih =>
    let ord := ((catalog c).map (fun o => (o, get o))).mergeSort
      (fun x y => decide (x.2 ≤ y.2))
    let call := fun o v => canonicalVisits (nextCall o) j v get
    have hp : e ∈ (catalog c).map Event.read ++ (orderedVisits call t ord).1 := he
    rcases List.mem_append.mp hp with h | h
    · obtain ⟨o, ho, rfl⟩ := List.mem_map.mp h
      exact Or.inl ((catalog_mem.mp ho).1)
    · obtain ⟨p, hp, _, hb⟩ := orderedVisits_event_origin call t ord e h
      have hperm : ord.Perm ((catalog c).map (fun o => (o, get o))) := List.mergeSort_perm _ _
      obtain ⟨o, ho, rfl⟩ := List.mem_map.mp (hperm.mem_iff.mp hp)
      rcases hb with rfl | ⟨hbelow,hsub⟩
      · exact Or.inl ((catalog_mem.mp ho).1)
      · rcases ih (nextCall o) (get o) hbelow with hs | ⟨q,hq,hqOrder⟩
        · exact Or.inr ⟨o,hs.symm,(((List.singleton_sublist.mpr hbelow).cons_cons
              (Event.enter o)).trans hsub).trans (List.sublist_append_right _ _)⟩
        · exact Or.inr ⟨q,hq,(hqOrder.trans ((List.sublist_cons_self _ _).trans hsub)).trans
              (List.sublist_append_right _ _)⟩

/-- Identify the suffix occurrence marked by a split. This rules out
using an ancestor found after the actual occurrence at which we stop. -/
theorem pair_sublist_before_split {α : Type*} {p e : α} {left right : List α}
    (hd : (left ++ e :: right).Nodup) (hb : [p,e] <+ (left ++ e :: right)) :
    p ∈ left := by
  induction left with
  | nil =>
    simp only [List.nil_append] at hd hb
    rcases List.sublist_cons_iff.mp hb with h | ⟨l,hl,hs⟩
    · exact ((List.nodup_cons.mp hd).1 (h.subset (by simp))).elim
    · have hp := (List.cons.inj hl).2
      exact ((List.nodup_cons.mp hd).1 (hs.subset (by simp [← hp]))).elim
  | cons a as ih =>
    have hb' : [p,e] <+ a :: (as ++ e :: right) := hb
    rcases List.sublist_cons_iff.mp hb' with h | ⟨l,hl,_⟩
    · exact List.mem_cons_of_mem _ (ih (List.nodup_cons.mp hd).2 h)
    · exact List.mem_cons.mpr (Or.inl (List.cons.inj hl).1)

/-- Work with either one or two independently executed roots, after
discarding every other root's transcript. -/
theorem pair_of_replays_admits_actual_prefix (hinit : ∀ T ∈ os, Eligible g T)
    (c d : Call Root g os L) (hc : Regular (physicalCall c)) (hd : Regular (physicalCall d))
    (fuel : Nat) (t u : V) (get : Address Root g os L → V)
    (hab : fuel + c.history.back.length ≤ L+1) (hbd : fuel + d.history.back.length ≤ L+1)
    (hroot : c.root ≠ d.root) {pre post : List (Event (Address Root g os L))}
    {e : Event (Address Root g os L)}
    (hSplit : (canonicalVisits c fuel t get).1 ++ (canonicalVisits d fuel u get).1 = pre ++ e :: post) :
    (e.address ∈ catalog e.address.1 ∧ Regular (physicalCall e.address.1)) ∧
    (e.address.1 = c ∨ e.address.1 = d ∨
      ∃ p, .enter p ∈ pre ∧ nextCall p = e.address.1) := by
  have hg : e ∈ (canonicalVisits c fuel t get).1 ++ (canonicalVisits d fuel u get).1 := by simp [hSplit]
  have hn : (pre ++ e :: post).Nodup :=
    hSplit ▸ two_canonical_replays_nodup c d fuel t u get hab hbd hroot
  rcases List.mem_append.mp hg with hm | hm
  · refine ⟨event_catalog_regular hinit c hc fuel t get e hm, ?_⟩
    rcases entry_or_root c fuel t get e hm with h | ⟨p,hnxt,hs⟩
    · exact Or.inl h
    · have hs' : [.enter p,e] <+ pre ++ e :: post := hSplit ▸ hs.trans
        (List.sublist_append_left _ _)
      exact Or.inr (Or.inr ⟨p,pair_sublist_before_split hn hs',hnxt⟩)
  · refine ⟨event_catalog_regular hinit d hd fuel u get e hm, ?_⟩
    rcases entry_or_root d fuel u get e hm with h | ⟨p,hnxt,hs⟩
    · exact Or.inr (Or.inl h)
    · have hs' : [.enter p,e] <+ pre ++ e :: post := hSplit ▸ hs.trans
        (List.sublist_append_right _ _)
      exact Or.inr (Or.inr ⟨p,pair_sublist_before_split hn hs',hnxt⟩)

theorem single_replay_admits_actual_prefix (hinit : ∀ T ∈ os, Eligible g T)
    (c : Call Root g os L) (hc : Regular (physicalCall c))
    (fuel : Nat) (t : V) (get : Address Root g os L → V)
    (hab : fuel + c.history.back.length ≤ L+1) {pre post : List (Event (Address Root g os L))}
    {e : Event (Address Root g os L)}
    (hSplit : (canonicalVisits c fuel t get).1 = pre ++ e :: post) :
    (e.address ∈ catalog e.address.1 ∧ Regular (physicalCall e.address.1)) ∧
    (e.address.1 = c ∨ ∃ p, .enter p ∈ pre ∧ nextCall p = e.address.1) := by
  have hg : e ∈ (canonicalVisits c fuel t get).1 := by simp [hSplit]
  have hn : (pre ++ e :: post).Nodup := hSplit ▸ canonicalVisits_nodup c fuel t get hab
  refine ⟨event_catalog_regular hinit c hc fuel t get e hg, ?_⟩
  rcases entry_or_root c fuel t get e hg with h | ⟨p,hnxt,hs⟩
  · exact Or.inl h
  · exact Or.inr ⟨p,pair_sublist_before_split hn (hSplit ▸ hs),hnxt⟩

end
end JSP960.BookSingleSurvival.TapeSupport
