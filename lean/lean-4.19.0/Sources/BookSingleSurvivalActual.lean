module

public import BookSingleSurvivalEager
public import RemovalProcess
@[expose] public section

/-!
# Actual chronological survival for the triangle-removal priority scan

The earlier eager program describes logical queries and the coupling preserves
its shared-clock law. Here the shared-clock singleton/paired recursion is
identified with actual edge presence in the verified finite removal scan
when numerical priorities order the offered physical triangles.
-/

namespace JSP960.BookSingleSurvival.Actual

open TerminalInvariants RemovalProcess Eager

local instance : BEq Edge := instBEqOfDecidableEq

def prior (prio : Offer → Nat) (t : Nat) (offers : List Offer) : List Offer :=
  offers.filter (fun T => decide (prio T < t))

def untouched (g : Graph) (offers : List Offer) (prio : Offer → Nat)
    (e : Edge) (t : Nat) : Prop :=
  e ∈ (scan g (prior prio t offers)).1

def accepted (g : Graph) (offers : List Offer) (T : Offer) : Prop :=
  T ∈ (scan g offers).2

theorem accepted_mem_offers (g : Graph) (offers : List Offer) {T : Offer}
    (h : accepted g offers T) : T ∈ offers := by
  induction offers generalizing g with
  | nil => simp [accepted, scan] at h
  | cons U os ih =>
    by_cases hu : Eligible g U
    · simp only [accepted, scan, ite_eq_left hu, List.mem_cons] at h
      exact h.elim (fun hT => List.mem_cons.mpr (Or.inl hT))
        (fun hm => List.mem_cons_of_mem _ (ih _ hm))
    · exact List.mem_cons_of_mem _ (ih _ (by simpa [accepted, scan, hu] using h))

private theorem mem_remove_iff_survives (g : Graph) (hg : g.Nodup) (T : Offer) (e : Edge) :
    e ∈ removeOffer g T ↔ e ∈ g ∧ e ∉ T.edges := by
  constructor
  · intro he
    exact ⟨mem_of_mem_remove he, fun ht => not_mem_remove_of_touched hg ht he⟩
  · rintro ⟨he, ht⟩
    simp only [Offer.edges, List.mem_cons, List.not_mem_nil, or_false] at ht
    unfold removeOffer
    exact (List.mem_erase_of_ne (fun h => ht (Or.inr (Or.inr h)))).mpr
      ((List.mem_erase_of_ne (fun h => ht (Or.inr (Or.inl h)))).mpr
        ((List.mem_erase_of_ne (fun h => ht (Or.inl h))).mpr he))

/-- An initially present edge is still present exactly if no accepted
offer in the specified scan prefix hits it. -/
theorem mem_scan_iff_no_accepted_touch (g : Graph) (hg : g.Nodup)
    (offers : List Offer) (e : Edge) :
    e ∈ (scan g offers).1 ↔ e ∈ g ∧ ∀ T ∈ (scan g offers).2, e ∉ T.edges := by
  induction offers generalizing g with
  | nil => simp [scan]
  | cons T rest ih =>
    by_cases ht : Eligible g T
    · simp only [scan, ite_eq_left ht, List.forall_mem_cons]
      rw [ih _ (remove_nodup hg T), mem_remove_iff_survives g hg]
      tauto
    · simpa [scan, ht] using ih g hg

/-- Greedy acceptance at a physical clock is exactly eligibility after the
sublist with strictly earlier clocks. Strict sorting ensures there is no
distinct offer at the same clock in this list. -/
theorem accepted_iff_before (prio : Offer → Nat) (g : Graph)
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
          · exact Nat.lt_irrefl _
          · exact Nat.not_lt_of_ge (hhead S hs).le
        simp [hnot]
      rw [hnil]
      by_cases he : Eligible g T
      · simp [accepted, scan, he]
      · have hout : T ∉ rest := fun ht => Nat.lt_irrefl _ (hhead T ht)
        have hacc : ¬accepted g rest T := fun hac => hout (accepted_mem_offers _ _ hac)
        simpa [accepted, scan, he] using hacc
    · have earlier := hhead T hrest
      have hne : T ≠ U := by
        intro he
        subst U
        exact Nat.lt_irrefl _ earlier
      by_cases he : Eligible g U
      · simpa [accepted, scan, he, hne, prior, earlier] using
          (ih (removeOffer g U) htail hrest)
      · simpa [accepted, scan, he, prior, earlier] using (ih g htail hrest)

theorem prior_prior {prio : Offer → Nat} {s t : Nat} (h : s ≤ t) (os : List Offer) :
    prior prio s (prior prio t os) = prior prio s os := by
  unfold prior
  rw [List.filter_filter]
  congr 1
  funext a
  by_cases hs : prio a < s
  · have ht : prio a < t := Nat.lt_of_lt_of_le hs h
    simp [hs, ht]
  · simp [hs]

theorem accepted_prior_iff (prio : Offer → Nat) (g : Graph) (os : List Offer)
    (hs : os.Pairwise (fun U T => prio U < prio T))
    {T : Offer} {t : Nat} (hT : T ∈ os) (ht : prio T < t) :
    accepted g (prior prio t os) T ↔ accepted g os T := by
  have hm : T ∈ prior prio t os := by simpa [prior, ht] using hT
  have hsorted : (prior prio t os).Pairwise (fun U T => prio U < prio T) :=
    hs.filter _
  rw [accepted_iff_before prio g _ hsorted hm, accepted_iff_before prio g os hs hT,
      prior_prior ht.le]

theorem untouched_iff (prio : Offer → Nat) (g : Graph) (hg : g.Nodup)
    (os : List Offer) (hs : os.Pairwise (fun U T => prio U < prio T))
    (e : Edge) (t : Nat) :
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

def focusAlive (g : Graph) (os : List Offer) (prio : Offer → Nat)
    (focus : Finset Edge) (t : Nat) : Prop :=
  ∀ e ∈ focus, untouched g os prio e t

def candidate (focus : Finset Edge) (parent : Option Offer) (T : Offer) : Prop :=
  some T ≠ parent ∧ ∃ e ∈ focus, e ∈ T.edges

/-- The genuine finite scan's backward recurrence. The omitted parent
must have priority exactly at the threshold, so it cannot be accepted
strictly before it. The child focus removes the candidate's shared edges;
under the physical singleton/pair incidence rule this leaves two edges. -/
theorem focus_recurrence (prio : Offer → Nat) (g : Graph) (hg : g.Nodup)
    (os : List Offer) (hs : os.Pairwise (fun U T => prio U < prio T))
    (focus : Finset Edge) (hfocus : ∀ e ∈ focus, e ∈ g)
    (parent : Option Offer) (t : Nat) (hpar : ∀ T, parent = some T → prio T = t) :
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
      exact Nat.lt_irrefl t ((hpar T hp.symm) ▸ ht)
    have hchild : focusAlive g os prio (T.edges.toFinset \ focus) (prio T) := by
      have hel := (accepted_iff_before prio g os hs hT).mp hacc
      intro f hmem
      have hm : f ∈ T.edges := by simpa using (Finset.mem_sdiff.mp hmem).1
      exact eligible_iff_edges.mp hel f hm
    exact hh T hT ⟨hnot, e, hf, he⟩ ht hchild

/-- Logical calls carry a physical focus and, off the root, precisely the
parent type omitted from their eager list. -/
structure FocusCall where
  focus : Finset Edge
  parent : Option Offer

/-- Extensional checks on an occurrence presentation for this fixed
handoff. Each parent call lists just the present physical candidates,
and its child's focus is the remaining resources of the chosen triangle.
A concrete occurrence tree additionally gives each logical child its own
address. -/
structure Presentation (O : Type*) (C : Type*) (g : Graph) (os : List Offer) where
  data : C → FocusCall
  kind : O → Offer
  next : O → C
  catalog : C → List O
  focusInHost : ∀ c e, e ∈ (data c).focus → e ∈ g
  sound : ∀ c o, o ∈ catalog c → kind o ∈ os ∧ candidate (data c).focus (data c).parent (kind o)
  complete : ∀ c T, T ∈ os → candidate (data c).focus (data c).parent T →
    ∃ o ∈ catalog c, kind o = T
  childFocus : ∀ c o, o ∈ catalog c →
    (data (next o)).focus = (kind o).edges.toFinset \ (data c).focus
  childParent : ∀ c o, o ∈ catalog c → (data (next o)).parent = some (kind o)

/-- At fixed real shared priorities, the eager occurrence evaluator really
computes whether all focus edges remain before the threshold in the
verified priority scan. The finite natural rank t bounds the required
recursive fuel, with no assumption of independent resource survival. -/
theorem scanner_actual_of_fuel {O C : Type*} {g : Graph} {os : List Offer}
    (P : Presentation O C g os) (hg : g.Nodup) (prio : Offer → Nat)
    (hs : os.Pairwise (fun U T => prio U < prio T))
    (fuel : Nat) (c : C) (t : Nat) (hft : t ≤ fuel)
    (hpar : ∀ T, (P.data c).parent = some T → prio T = t) :
    ((scanner (fun o => P.catalog (P.next o)) fuel t (P.catalog c)).run
      (fun o => prio (P.kind o))).2 = true ↔ focusAlive g os prio (P.data c).focus t := by
  induction fuel generalizing c t with
  | zero =>
    have ht : t = 0 := by omega
    subst t
    change true = true ↔ focusAlive g os prio (P.data c).focus 0
    rw [focus_recurrence prio g hg os hs _ (P.focusInHost c) _ _ hpar]
    simp
  | succ k ih =>
    rw [scanner_succ_survives_iff,
        focus_recurrence prio g hg os hs _ (P.focusInHost c) _ _ hpar]
    have hchild (o : O) (ho : o ∈ P.catalog c) (ht : prio (P.kind o) < t) :
        ((scanner (fun z => P.catalog (P.next z)) k (prio (P.kind o))
          (P.catalog (P.next o))).run (fun z => prio (P.kind z))).2 = false ↔
          ¬focusAlive g os prio ((P.kind o).edges.toFinset \ (P.data c).focus)
            (prio (P.kind o)) := by
      have hk : prio (P.kind o) ≤ k := by omega
      have hp : ∀ T, (P.data (P.next o)).parent = some T → prio T = prio (P.kind o) := by
        intro T he
        rw [P.childParent c o ho] at he
        obtain rfl := Option.some.inj he
        rfl
      have htail := ih (P.next o) (prio (P.kind o)) hk hp
      rw [P.childFocus c o ho] at htail
      constructor
      · intro hfalse htrue
        have hcon := htail.mpr htrue
        rw [hfalse] at hcon
        cases hcon
      · intro hno
        cases he :
          ((scanner (fun z => P.catalog (P.next z)) k (prio (P.kind o))
            (P.catalog (P.next o))).run (fun z => prio (P.kind z))).2
        · rfl
        · exact (hno (htail.mp he)).elim
    constructor
    · intro h T hT hc hlt
      obtain ⟨o, ho, rfl⟩ := P.complete c T hT hc
      exact (hchild o ho hlt).mp (h o ho hlt)
    · intro h o ho hlt
      obtain ⟨hm, hc⟩ := P.sound c o ho
      exact (hchild o ho hlt).mpr (h (P.kind o) hm hc hlt)

/-- The shared eager book answers precisely the terminal all-spokes event
when the cutoff is beyond every physical priority and its listed calls
are roots. -/
theorem eager_book_terminal_iff {O C : Type*} {g : Graph} {os : List Offer}
    (P : Presentation O C g os) (hg : g.Nodup) (prio : Offer → Nat)
    (hs : os.Pairwise (fun U T => prio U < prio T))
    (fuel cutoff : Nat) (hft : cutoff ≤ fuel)
    (hcut : ∀ T ∈ os, prio T < cutoff)
    (roots : List C) (hroot : ∀ c ∈ roots, (P.data c).parent = none) :
    ((book (fun o => P.catalog (P.next o)) fuel
        (roots.map (fun c => (cutoff, P.catalog c)))).run
        (fun o => prio (P.kind o))).2 = true ↔
      ∀ c ∈ roots, ∀ e ∈ (P.data c).focus, e ∈ (scan g os).1 := by
  have he : prior prio cutoff os = os := by
    unfold prior
    exact List.filter_eq_self.mpr (by simpa using hcut)
  rw [book_survives_iff, List.forall_mem_map]
  apply forall_congr'
  intro c
  apply imp_congr_right
  intro hc
  rw [scanner_actual_of_fuel P hg prio hs fuel c cutoff hft (by simp [hroot c hc])]
  simp [focusAlive, untouched, he]

end JSP960.BookSingleSurvival.Actual
