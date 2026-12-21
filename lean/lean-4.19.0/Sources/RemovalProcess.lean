module

public import TerminalInvariants
@[expose] public section

/-!
# A finite priority scan for random greedy triangle removal

The list of offers is the priority order. All results below are pathwise,
so they apply equally to any subsequent distribution on this order.
The graph encoding uses ordered edge records, with each edge stored once.
-/

namespace JSP960.RemovalProcess

open TerminalInvariants

local instance : BEq Edge := instBEqOfDecidableEq

structure Offer where
  a : Nat
  b : Nat
  c : Nat
  ab : a < b
  bc : b < c

def Offer.edges (t : Offer) : List Edge :=
  [(t.a, t.b), (t.b, t.c), (t.a, t.c)]

def Eligible (g : Graph) (t : Offer) : Prop :=
  (t.a, t.b) ∈ g ∧ (t.b, t.c) ∈ g ∧ (t.a, t.c) ∈ g

instance (g : Graph) (t : Offer) : Decidable (Eligible g t) :=
  inferInstanceAs (Decidable ((_ : Edge) ∈ g ∧ (_ : Edge) ∈ g ∧ (_ : Edge) ∈ g))

def removeOffer (g : Graph) (t : Offer) : Graph :=
  ((g.erase (t.a, t.b)).erase (t.b, t.c)).erase (t.a, t.c)

def scan (g : Graph) : List Offer → Graph × List Offer
  | [] => (g, [])
  | t :: ts =>
    if Eligible g t then
      let r := scan (removeOffer g t) ts
      (r.1, t :: r.2)
    else scan g ts

theorem eligible_iff_edges {g : Graph} {t : Offer} :
    Eligible g t ↔ ∀ e ∈ t.edges, e ∈ g := by
  simp [Eligible, Offer.edges]

theorem mem_of_mem_remove {g : Graph} {t : Offer} {e : Edge}
    (hm : e ∈ removeOffer g t) : e ∈ g :=
  List.mem_of_mem_erase (List.mem_of_mem_erase (List.mem_of_mem_erase hm))

theorem remove_nodup {g : Graph} (hg : g.Nodup) (t : Offer) :
    (removeOffer g t).Nodup :=
  ((hg.erase _).erase _).erase _

theorem not_mem_remove_of_touched {g : Graph} {t : Offer} {e : Edge}
    (hg : g.Nodup) (he : e ∈ t.edges) : e ∉ removeOffer g t := by
  simp [Offer.edges] at he
  rcases he with rfl | rfl | rfl
  · intro hm
    exact hg.not_mem_erase (List.mem_of_mem_erase (List.mem_of_mem_erase hm))
  · intro hm
    exact (hg.erase _).not_mem_erase (List.mem_of_mem_erase hm)
  · exact ((hg.erase _).erase _).not_mem_erase

theorem mem_of_mem_scan (ts : List Offer) (g : Graph) {e : Edge}
    (he : e ∈ (scan g ts).1) : e ∈ g := by
  induction ts generalizing g with
  | nil => exact he
  | cons t ts ih =>
    by_cases h : Eligible g t
    · exact mem_of_mem_remove (ih _ (by simpa [scan, h] using he))
    · exact ih _ (by simpa [scan, h] using he)

theorem scan_nodup (ts : List Offer) (g : Graph) (hg : g.Nodup) :
    (scan g ts).1.Nodup := by
  induction ts generalizing g with
  | nil => exact hg
  | cons t ts ih =>
    by_cases h : Eligible g t
    · simpa [scan, h] using ih _ (remove_nodup hg t)
    · simpa [scan, h] using ih _ hg

/-- Every retained target edge rules out an accepted offer touching it. -/
theorem accepted_avoids_target (ts : List Offer) (g : Graph) (hg : g.Nodup)
    (target : Edge → Prop)
    (hkeep : ∀ e, target e → e ∈ (scan g ts).1) :
    ∀ t ∈ (scan g ts).2, ∀ e ∈ t.edges, ¬target e := by
  induction ts generalizing g with
  | nil => simp [scan]
  | cons t ts ih =>
    by_cases h : Eligible g t
    · have hkeep' : ∀ e, target e → e ∈ (scan (removeOffer g t) ts).1 := by
        intro e he
        simpa [scan, h] using hkeep e he
      intro u hu e he htarget
      simp only [scan, ite_eq_left h, List.mem_cons] at hu
      rcases hu with rfl | hu
      · exact not_mem_remove_of_touched hg he (mem_of_mem_scan ts _ (hkeep' e htarget))
      · exact ih _ (remove_nodup hg t) hkeep' u hu e he htarget
    · simpa [scan, h] using ih g hg (by simpa [scan, h] using hkeep)

/-- Deleting any collection of rejected offers preserves the full accepted
    order and the final graph. It makes no claim off the stated event. -/
theorem scan_filter_of_rejected (ts : List Offer) (g : Graph) (keep : Offer → Bool)
    (hgood : ∀ t ∈ (scan g ts).2, keep t = true) :
    scan g (ts.filter keep) = scan g ts := by
  induction ts generalizing g with
  | nil => rfl
  | cons t ts ih =>
    by_cases h : Eligible g t
    · have ht : keep t = true := hgood t (by simp [scan, h])
      have hs : ∀ u ∈ (scan (removeOffer g t) ts).2, keep u = true := by
        intro u hu
        exact hgood u (by simp [scan, h, hu])
      simp [ht, scan, h, ih _ hs]
    · have hs : ∀ u ∈ (scan g ts).2, keep u = true := by
        simpa [scan, h] using hgood
      cases ht : keep t <;> simp [ht, scan, h, ih _ hs]

/-- On the event all target edges survive, disabling any offers containing
    a target edge (in particular two target edges) preserves the accepted path. -/
theorem scan_filter_of_targets_survive (ts : List Offer) (g : Graph) (hg : g.Nodup)
    (target : Edge → Prop) (keep : Offer → Bool)
    (hdisabled : ∀ t, keep t = false → ∃ e ∈ t.edges, target e)
    (hkeep : ∀ e, target e → e ∈ (scan g ts).1) :
    scan g (ts.filter keep) = scan g ts := by
  apply scan_filter_of_rejected
  intro t ht
  cases hk : keep t with
  | true => rfl
  | false =>
    obtain ⟨e, he, htarget⟩ := hdisabled t hk
    exact False.elim (accepted_avoids_target ts g hg target hkeep t ht e he htarget)

theorem step_of_eligible {g : Graph} {t : Offer} (h : Eligible g t) :
    Step g (removeOffer g t) := by
  have hb : (t.b, t.c) ∈ g.erase (t.a, t.b) :=
    (List.mem_erase_of_ne (by intro e; have hh := congrArg Prod.fst e; have := t.ab; omega)).mpr h.2.1
  have hc₁ : (t.a, t.c) ∈ g.erase (t.a, t.b) :=
    (List.mem_erase_of_ne (by intro e; have hh := congrArg Prod.snd e; have := t.bc; omega)).mpr h.2.2
  have hc : (t.a, t.c) ∈ (g.erase (t.a, t.b)).erase (t.b, t.c) :=
    (List.mem_erase_of_ne (by intro e; have hh := congrArg Prod.fst e; have := t.ab; omega)).mpr hc₁
  have hp := (List.perm_cons_erase h.1).trans
    (((List.perm_cons_erase hb).trans ((List.perm_cons_erase hc).cons (t.b, t.c))).cons (t.a, t.b))
  exact Step.remove _ _ t.a t.b t.c _ _ _ (Nat.ne_of_lt t.ab) (Nat.ne_of_lt t.bc)
    (Ne.symm (Nat.ne_of_lt (Nat.lt_trans t.ab t.bc))) (Or.inl rfl) (Or.inl rfl) (Or.inr rfl) hp

private theorem Runs.prepend {g g' g'' : Graph} (h : Step g g') (hr : Runs g' g'') :
    Runs g g'' := by
  induction hr with
  | refl => exact Runs.tail (Runs.refl _) h
  | tail _ hs ih => exact Runs.tail ih hs

/-- The accepted steps of a scan form a legal triangle-removal run. -/
theorem scan_runs (ts : List Offer) (g : Graph) :
    Runs g (scan g ts).1 := by
  induction ts generalizing g with
  | nil => exact Runs.refl _
  | cons t ts ih =>
    by_cases h : Eligible g t
    · simpa [scan, h] using Runs.prepend (step_of_eligible h) (ih (removeOffer g t))
    · simpa [scan, h] using ih g

/-- All initial offers that are actually scanned are ineligible at the end. -/
theorem no_scanned_offer_eligible (ts : List Offer) (g : Graph) (hg : g.Nodup) :
    ∀ t ∈ ts, ¬Eligible (scan g ts).1 t := by
  induction ts generalizing g with
  | nil => simp
  | cons t ts ih =>
    intro u hu hf
    rcases List.mem_cons.mp hu with rfl | hu
    · by_cases h : Eligible g u
      · have hm : (u.a, u.b) ∈ (scan (removeOffer g u) ts).1 := by
          simpa [scan, h] using hf.1
        exact not_mem_remove_of_touched hg (by simp [Offer.edges]) (mem_of_mem_scan ts _ hm)
      · apply h
        rw [eligible_iff_edges] at hf ⊢
        intro e he
        exact mem_of_mem_scan (u :: ts) g (hf e he)
    · by_cases h : Eligible g t
      · exact ih _ (remove_nodup hg t) u hu (by simpa [scan, h] using hf)
      · exact ih _ hg u hu (by simpa [scan, h] using hf)

/-- Each undirected edge is stored with smaller endpoint first. -/
def Canonical (g : Graph) : Prop :=
  ∀ e ∈ g, e.1 < e.2

private theorem adjacent_mem_sorted {g : Graph} (hg : Canonical g)
    {a b : Nat} (hlt : a < b) (h : adjacent g a b) : (a, b) ∈ g := by
  rcases h with h | h
  · exact h
  · have h' := hg (b, a) h
    exact False.elim ((Nat.not_lt_of_ge (Nat.le_of_lt hlt)) h')

private theorem adjacent_symm {g : Graph} {a b : Nat} (h : adjacent g a b) :
    adjacent g b a := h.symm

/-- Any triangle present in a canonically stored graph has an eligible
    sorted offer. No finite vertex bound is needed for this conversion. -/
theorem exists_eligible_of_triangle {g : Graph} (hg : Canonical g)
    {a b c : Nat} (h : triangle g a b c) : ∃ t : Offer, Eligible g t := by
  obtain ⟨nab, nbc, nca, hab, hbc, hca⟩ := h
  have hba := adjacent_symm hab
  have hcb := adjacent_symm hbc
  have hac := adjacent_symm hca
  by_cases ab : a < b
  · by_cases bc : b < c
    · exact ⟨⟨a, b, c, ab, bc⟩, adjacent_mem_sorted hg ab hab,
        adjacent_mem_sorted hg bc hbc, adjacent_mem_sorted hg (Nat.lt_trans ab bc) hac⟩
    · by_cases ac : a < c
      · have cb : c < b := by omega
        exact ⟨⟨a, c, b, ac, cb⟩, adjacent_mem_sorted hg ac hac,
          adjacent_mem_sorted hg cb hcb, adjacent_mem_sorted hg ab hab⟩
      · have ca : c < a := by omega
        exact ⟨⟨c, a, b, ca, ab⟩, adjacent_mem_sorted hg ca hca,
          adjacent_mem_sorted hg ab hab, adjacent_mem_sorted hg (Nat.lt_trans ca ab) hcb⟩
  · have ba : b < a := by omega
    by_cases ac : a < c
    · exact ⟨⟨b, a, c, ba, ac⟩, adjacent_mem_sorted hg ba hba,
        adjacent_mem_sorted hg ac hac, adjacent_mem_sorted hg (Nat.lt_trans ba ac) hbc⟩
    · by_cases bc : b < c
      · have ca : c < a := by omega
        exact ⟨⟨b, c, a, bc, ca⟩, adjacent_mem_sorted hg bc hbc,
          adjacent_mem_sorted hg ca hca, adjacent_mem_sorted hg ba hba⟩
      · have cb : c < b := by omega
        exact ⟨⟨c, b, a, cb, ba⟩, adjacent_mem_sorted hg cb hcb,
          adjacent_mem_sorted hg ba hba, adjacent_mem_sorted hg (Nat.lt_trans cb ba) hca⟩

/-- An offer list covering all initial triangles ends at a genuine terminal
    graph: later deletions cannot create a new eligible triangle. -/
theorem complete_scan_is_terminal (ts : List Offer) (g : Graph)
    (hn : g.Nodup) (hg : Canonical g)
    (hc : ∀ t, Eligible g t → t ∈ ts) :
    IsTerminal (scan g ts).1 := by
  rintro ⟨a, b, c, htri⟩
  have hg' : Canonical (scan g ts).1 := fun e he => hg e (mem_of_mem_scan ts g he)
  obtain ⟨t, ht⟩ := exists_eligible_of_triangle hg' htri
  have ht₀ : Eligible g t := by
    rw [eligible_iff_edges] at ht ⊢
    intro e he
    exact mem_of_mem_scan ts g (ht e he)
  exact no_scanned_offer_eligible ts g hn t (hc t ht₀) ht

end JSP960.RemovalProcess
