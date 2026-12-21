module

public import BookJointSurvivalPaidDecoder
@[expose] public section

/-! An actual atomless priority scan, with no rounding or loss of
probability. Its raw-cap cutoff uses exhaustion of descending calls,
not a bound on the cardinality of the entire physical catalogue. -/

namespace JSP960.BookJointSurvival.ChronologicalScan
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual
open JSP960.BookSingleSurvival.Eager Timeline
variable {V : Type*} [LinearOrder V]

def prior (prio : Offer → V) (t : V) (offers : List Offer) : List Offer :=
  offers.filter (fun T => decide (prio T < t))

def untouched (g : Graph) (offers : List Offer) (prio : Offer → V)
    (e : Edge) (t : V) : Prop :=
  e ∈ (scan g (prior prio t offers)).1

/-- Greedy acceptance at a physical clock is exactly eligibility after the
sublist with strictly earlier clocks. Strict sorting ensures there is no
distinct offer at the same clock in this list. -/
theorem accepted_iff_before (prio : Offer → V) (g : Graph)
    (offers : List Offer) (sorted : offers.Pairwise (fun S T => prio S < prio T))
    {T : Offer} (hT : T ∈ offers) :
    accepted g offers T ↔ Eligible (scan g (prior prio (prio T) offers)).1 T := by
  induction offers generalizing g with
  | nil => cases hT
  | cons U rest ih =>
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp sorted
    rcases List.mem_cons.mp hT with rfl | hrest
    · have hnil : prior prio (prio T) (T :: rest) = [] := by
        unfold prior
        apply List.filter_eq_nil_iff.mpr
        intro S hm
        have hnot : ¬prio S < prio T := by
          rcases List.mem_cons.mp hm with rfl | hs
          · exact lt_irrefl _
          · exact not_lt_of_ge (hhead S hs).le
        simp [hnot]
      rw [hnil]
      by_cases he : Eligible g T
      · simp [accepted, scan, he]
      · have hout : T ∉ rest := fun ht => lt_irrefl _ (hhead T ht)
        have hacc : ¬accepted g rest T := fun hac => hout (accepted_mem_offers _ _ hac)
        simpa [accepted, scan, he] using hacc
    · have earlier := hhead T hrest
      have hne : T ≠ U := by
        intro he
        subst U
        exact lt_irrefl _ earlier
      by_cases he : Eligible g U
      · simpa [accepted, scan, he, hne, prior, earlier] using
          (ih (removeOffer g U) htail hrest)
      · simpa [accepted, scan, he, prior, earlier] using (ih g htail hrest)

theorem prior_prior {prio : Offer → V} {s t : V} (h : s ≤ t) (os : List Offer) :
    prior prio s (prior prio t os) = prior prio s os := by
  unfold prior
  rw [List.filter_filter]
  congr 1
  funext a
  by_cases hs : prio a < s
  · have ht : prio a < t := lt_of_lt_of_le hs h
    simp [hs, ht]
  · simp [hs]

theorem accepted_prior_iff (prio : Offer → V) (g : Graph) (os : List Offer)
    (hs : os.Pairwise (fun U T => prio U < prio T))
    {T : Offer} {t : V} (hT : T ∈ os) (ht : prio T < t) :
    accepted g (prior prio t os) T ↔ accepted g os T := by
  have hm : T ∈ prior prio t os := by simpa [prior, ht] using hT
  have hsorted : (prior prio t os).Pairwise (fun U T => prio U < prio T) :=
    hs.filter _
  rw [accepted_iff_before prio g _ hsorted hm, accepted_iff_before prio g os hs hT,
      prior_prior ht.le]

theorem untouched_iff (prio : Offer → V) (g : Graph) (hg : g.Nodup)
    (os : List Offer) (hs : os.Pairwise (fun U T => prio U < prio T))
    (e : Edge) (t : V) :
    untouched g os prio e t ↔
      e ∈ g ∧ ∀ T ∈ os, prio T < t → accepted g os T → e ∉ T.edges := by
  unfold untouched
  rw [mem_scan_iff_no_accepted_touch g hg]
  constructor
  · rintro ⟨he, h⟩
    refine ⟨he, ?_⟩
    intro T hT ht hacc
    exact h T ((accepted_prior_iff prio g os hs hT ht).mpr hacc)
  · rintro ⟨he, h⟩
    refine ⟨he, ?_⟩
    intro T hT
    have hearly : T ∈ prior prio t os := accepted_mem_offers g _ hT
    have hp : T ∈ os ∧ prio T < t := by simpa [prior] using hearly
    exact h T hp.1 hp.2 ((accepted_prior_iff prio g os hs hp.1 hp.2).mp hT)

def focusAlive (g : Graph) (os : List Offer) (prio : Offer → V)
    (focus : Finset Edge) (t : V) : Prop :=
  ∀ e ∈ focus, untouched g os prio e t

def candidate (focus : Finset Edge) (parent : Option Offer) (T : Offer) : Prop :=
  some T ≠ parent ∧ ∃ e ∈ focus, e ∈ T.edges

/-- The genuine finite scan's backward recurrence. The omitted parent
must have priority exactly at the threshold, so it cannot be accepted
strictly before it. The child focus removes the candidate's shared edges;
under the physical singleton/pair incidence rule this leaves two edges. -/
theorem focus_recurrence (prio : Offer → V) (g : Graph) (hg : g.Nodup)
    (os : List Offer) (hs : os.Pairwise (fun U T => prio U < prio T))
    (focus : Finset Edge) (hfocus : ∀ e ∈ focus, e ∈ g)
    (parent : Option Offer) (t : V) (hpar : ∀ T, parent = some T → prio T = t) :
    focusAlive g os prio focus t ↔
      ∀ T ∈ os, candidate focus parent T → prio T < t →
        ¬focusAlive g os prio (T.edges.toFinset \ focus) (prio T) := by
  classical
  constructor
  · intro h T hT hc ht hchild
    have hela : Eligible (scan g (prior prio (prio T) os)).1 T := by
      rw [eligible_iff_edges]
      intro e he
      change untouched g os prio e (prio T)
      by_cases hf : e ∈ focus
      · obtain ⟨hinit, hn⟩ := (untouched_iff prio g hg os hs e t).mp (h e hf)
        exact (untouched_iff prio g hg os hs e (prio T)).mpr
          ⟨hinit, fun U hu hU ha => hn U hu (hU.trans ht) ha⟩
      · exact hchild e (by simp [he, hf])
    obtain ⟨e, hf, he⟩ := hc.2
    have hno := ((untouched_iff prio g hg os hs e t).mp (h e hf)).2
    exact hno T hT ht ((accepted_iff_before prio g os hs hT).mpr hela) he
  · intro hh e hf
    rw [untouched_iff prio g hg os hs]
    refine ⟨hfocus e hf, ?_⟩
    intro T hT ht hacc he
    have hnot : some T ≠ parent := by
      intro hp
      exact lt_irrefl t ((hpar T hp.symm) ▸ ht)
    have hchild : focusAlive g os prio (T.edges.toFinset \ focus) (prio T) := by
      have hel := (accepted_iff_before prio g os hs hT).mp hacc
      intro f hmem
      have hm : f ∈ T.edges := by simpa using (Finset.mem_sdiff.mp hmem).1
      exact eligible_iff_edges.mp hel f hm
    exact hh T hT ⟨hnot, e, hf, he⟩ ht hchild


set_option maxHeartbeats 1000000 in
theorem timed_actual_of_exhaustion {O C : Type*} {g : Graph} {os : List Offer}
    (P : Presentation O C g os) (hg : g.Nodup) (prio : Offer → V)
    (hs : os.Pairwise (fun U T => prio U < prio T)) (fuel : ℕ) (c : C) (t : V)
    (hNo : ¬ RawReach (prio ∘ P.kind) P.catalog P.next fuel c t)
    (hpar : ∀ T, (P.data c).parent = some T → prio T = t) :
    (timed (prio ∘ P.kind) P.catalog P.next fuel c t).2 = true ↔
    focusAlive g os prio (P.data c).focus t := by
  induction fuel generalizing c t with
  | zero => exact (hNo trivial).elim
  | succ k ih =>
    rw [show (timed (prio ∘ P.kind) P.catalog P.next (k+1) c t).2 =
      ((scanner (P.catalog ∘ P.next) (k+1) t (P.catalog c)).run (prio ∘ P.kind)).2
      from congrArg Prod.snd (timed_reads (prio ∘ P.kind) P.catalog P.next (k+1) c t)]
    rw [scanner_succ_survives_iff,
        focus_recurrence prio g hg os hs _ (P.focusInHost c) _ _ hpar]
    have hchild (o : O) (ho : o ∈ P.catalog c) (ht : prio (P.kind o) < t) :
        ((scanner (P.catalog ∘ P.next) k (prio (P.kind o))
          (P.catalog (P.next o))).run (prio ∘ P.kind)).2 = false ↔
          ¬focusAlive g os prio ((P.kind o).edges.toFinset \ (P.data c).focus)
            (prio (P.kind o)) := by
      have hp : ∀ T, (P.data (P.next o)).parent = some T → prio T = prio (P.kind o) := by
        intro T he
        rw [P.childParent c o ho] at he
        obtain rfl := Option.some.inj he
        rfl
      have htail := ih (P.next o) (prio (P.kind o)) (fun h => hNo ⟨o,ho,ht,h⟩) hp
      rw [P.childFocus c o ho] at htail
      rw [show (timed (prio ∘ P.kind) P.catalog P.next k (P.next o) (prio (P.kind o))).2 =
        ((scanner (P.catalog ∘ P.next) k (prio (P.kind o)) (P.catalog (P.next o))).run
          (prio ∘ P.kind)).2 from congrArg Prod.snd
            (timed_reads (prio ∘ P.kind) P.catalog P.next k (P.next o) (prio (P.kind o)))] at htail
      have hq := htail.not
      simpa only [← Bool.eq_false_iff] using hq
    constructor
    · intro h T hT hc hlt
      obtain ⟨o, ho, rfl⟩ := P.complete c T hT hc
      exact (hchild o ho hlt).mp (h o ho hlt)
    · intro h o ho hlt
      obtain ⟨hm, hc⟩ := P.sound c o ho
      exact (hchild o ho hlt).mpr (h (P.kind o) hm hc hlt)

/-- Terminal edge survival and the real continuous eager answers agree
on the very same physical tape when no raw descending path reaches the
cutoff. Sorting affects only the physical scan, not the address catalogue. -/
theorem timedBook_actual_of_exhaustion {O C : Type*} {g : Graph} {os : List Offer}
    (P : Presentation O C g os) (hg : g.Nodup) (prio : Offer → V)
    (ord : List Offer) (hOrder : ord.Perm os)
    (hs : ord.Pairwise (fun U T => prio U < prio T)) (fuel : ℕ) (t : V)
    (hcut : ∀ T ∈ os, prio T < t) (roots : List C)
    (hroot : ∀ c ∈ roots, (P.data c).parent = none)
    (hNo : ∀ c ∈ roots, ¬ RawReach (prio ∘ P.kind) P.catalog P.next fuel c t) :
    (timedBook (prio ∘ P.kind) P.catalog P.next fuel t roots).2 = true ↔
      ∀ c ∈ roots, ∀ e ∈ (P.data c).focus, e ∈ (scan g ord).1 := by
  let Q : Presentation O C g ord :=
    { P with
      sound := fun c o ho => ⟨hOrder.symm.mem_iff.mp (P.sound c o ho).1,(P.sound c o ho).2⟩
      complete := fun c T hT => P.complete c T (hOrder.mem_iff.mp hT) }
  have he : prior prio t ord = ord := by
    unfold prior
    apply List.filter_eq_self.mpr
    intro T hT
    exact decide_eq_true_eq.mpr (hcut T (hOrder.mem_iff.mp hT))
  rw [show (timedBook (prio ∘ P.kind) P.catalog P.next fuel t roots).2 =
       ((book (P.catalog ∘ P.next) fuel (roots.map fun c => (t,P.catalog c))).run
        (prio ∘ P.kind)).2
       from congrArg Prod.snd (timedBook_reads (prio ∘ P.kind) P.catalog P.next fuel t roots),
      book_survives_iff, List.forall_mem_map]
  apply forall_congr'
  intro c
  apply imp_congr_right
  intro hc
  rw [← show (timed (prio ∘ P.kind) P.catalog P.next fuel c t).2 =
      ((scanner (P.catalog ∘ P.next) fuel t (P.catalog c)).run (prio ∘ P.kind)).2
      from congrArg Prod.snd (timed_reads (prio ∘ P.kind) P.catalog P.next fuel c t)]
  rw [timed_actual_of_exhaustion Q hg prio hs fuel c t (hNo c hc) (by simp [Q,hroot c hc])]
  simp [Q,focusAlive,untouched,he]

end JSP960.BookJointSurvival.ChronologicalScan

