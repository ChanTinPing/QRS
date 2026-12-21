module

public import TrueFourCyclePivotalAncestry
public import BookJointSurvivalChronologicalScan
@[expose] public section

/-! Glue the paired pivot ancestry to the genuine chronological
deletion graph in each replica. The two tapes need not have the same
sorted order; each uses its own permutation of the same offer pool. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Eager
open JSP960.BookSingleSurvival.Visits
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookJointSurvival.ChronologicalScan
noncomputable section

variable {O C V : Type*} [LinearOrder V] {g : Graph} {os : List Offer}

private theorem path_labels_in_pool (P : Presentation O C g os)
    (c : C) (L : List Offer)
    (h : invocationPath P.catalog P.kind P.next c L) :
    ∀ T ∈ L, T ∈ os := by
  induction L generalizing c with
  | nil => simp
  | cons T L ih =>
    obtain ⟨o,ho,he,hTail⟩ := h
    intro u hu
    rcases List.mem_cons.mp hu with h | h
    · subst u
      rw [← he]
      exact (P.sound c o ho).1
    · exact ih (P.next o) hTail u h

/-- Any raw descending walk consists of distinct physical types in the
original pool. This gives an unconditional finite exhaustion cutoff,
without sacrificing the smaller analytic cutoff when it is available. -/
theorem physical_raw_exhaustion_full_roster (P : Presentation O C g os)
    (prio : Offer → V) (c : C) (t : V) :
    ¬ RawReach (prio ∘ P.kind) P.catalog P.next (os.length+1) c t := by
  classical
  intro h
  obtain ⟨L,hLen,hPath,hOrder,_⟩ :=
    rawReach_encodes_ordered prio P.kind P.catalog P.next (os.length+1) c t h
  have hN : L.Nodup := hOrder.imp (fun h => fun he => (lt_irrefl _ (he ▸ h)))
  have hsub : L.toFinset ⊆ os.toFinset := by
    intro u hu
    exact List.mem_toFinset.mpr (path_labels_in_pool P c L hPath u (List.mem_toFinset.mp hu))
  have h1 := Finset.card_le_card hsub
  have h2 := List.toFinset_card_le os
  rw [List.toFinset_card_of_nodup hN,hLen] at h1
  omega

/-- At a specified continuous cutoff, the capped local return value is
the actual survival of the root focus in this particular sorted tape. -/
theorem scannerVisits_eq_physical_focus (P : Presentation O C g os)
    (hg : g.Nodup) (prio : Offer → V) (ord : List Offer)
    (hOrd : ord.Perm os) (hs : ord.Pairwise (fun U T => prio U < prio T))
    (k : ℕ) (c : C) (t : V) (hn : ¬ RawReach (prio ∘ P.kind) P.catalog P.next k c t)
    (hp : ∀ T, (P.data c).parent = some T → prio T = t) :
    (scannerVisits (P.catalog ∘ P.next) (prio ∘ P.kind) k t (P.catalog c)).2 = true ↔
      focusAlive g ord prio (P.data c).focus t := by
  let Q : Presentation O C g ord :=
    { P with
      sound := fun c o ho => ⟨hOrd.symm.mem_iff.mp (P.sound c o ho).1, (P.sound c o ho).2⟩
      complete := fun c T hT => P.complete c T (hOrd.mem_iff.mp hT) }
  have eq : (scannerVisits (P.catalog ∘ P.next) (prio ∘ P.kind) k t (P.catalog c)).2 =
      (timed (prio ∘ P.kind) P.catalog P.next k c t).2 :=
    (congrArg Prod.snd (scannerVisits_replays _ _ _ _ _)).trans
      (congrArg Prod.snd (timed_reads _ _ _ _ _ _)).symm
  rw [eq]
  exact timed_actual_of_exhaustion Q hg prio hs k c t hn hp

/-- One real clock swap can change physical survival only via a
descending path of entered calls. The two orders are separate even
when the pivot jumps past many other physical types. -/
theorem physical_paired_pivot (P : Presentation O C g os) (hg : g.Nodup)
    (left right : Offer → V) (T : Offer)
    (hc : ∀ U, U ≠ T → left U = right U)
    (ordL ordR : List Offer) (hOL : ordL.Perm os) (hOR : ordR.Perm os)
    (hsL : ordL.Pairwise (fun U W => left U < left W))
    (hsR : ordR.Pairwise (fun U W => right U < right W))
    (k : ℕ) (c : C) (t : V) (hp : (P.data c).parent = none)
    (hl : ¬ RawReach (left ∘ P.kind) P.catalog P.next k c t)
    (hr : ¬ RawReach (right ∘ P.kind) P.catalog P.next k c t)
    (hA : focusAlive g ordL left (P.data c).focus t)
    (hB : ¬ focusAlive g ordR right (P.data c).focus t) :
    ∃ path, PairedPivotPath (P.catalog ∘ P.next) P.kind T
      k (left ∘ P.kind) (right ∘ P.kind) t (P.catalog c) path := by
  have hL := scannerVisits_eq_physical_focus P hg left ordL hOL hsL k c t hl
    (by simp [hp])
  have hR := scannerVisits_eq_physical_focus P hg right ordR hOR hsR k c t hr
    (by simp [hp])
  apply paired_pivot_path_of_signed_difference _ P.kind T k (left ∘ P.kind) (right ∘ P.kind)
    (fun o ho => hc (P.kind o) ho) t (P.catalog c) (hL.mpr hA)
  exact Bool.eq_false_iff.mpr (fun h => hB (hR.mp h))

theorem physical_paired_pivot_full_fuel (P : Presentation O C g os) (hg : g.Nodup)
    (left right : Offer → V) (T : Offer)
    (hc : ∀ U, U ≠ T → left U = right U)
    (ordL ordR : List Offer) (hOL : ordL.Perm os) (hOR : ordR.Perm os)
    (hsL : ordL.Pairwise (fun U W => left U < left W))
    (hsR : ordR.Pairwise (fun U W => right U < right W))
    (c : C) (t : V) (hp : (P.data c).parent = none)
    (hA : focusAlive g ordL left (P.data c).focus t)
    (hB : ¬ focusAlive g ordR right (P.data c).focus t) :
    ∃ path, PairedPivotPath (P.catalog ∘ P.next) P.kind T
      (os.length+1) (left ∘ P.kind) (right ∘ P.kind) t (P.catalog c) path :=
  physical_paired_pivot P hg left right T hc ordL ordR hOL hOR hsL hsR (os.length+1) c t hp
    (physical_raw_exhaustion_full_roster P left c t) (physical_raw_exhaustion_full_roster P right c t)
    hA hB

end
end JSP960.TrueFourCycle
