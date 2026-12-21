module

public import RemovalProcess
public import Mathlib.Data.List.Permutation
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Logic.Equiv.Basic
@[expose] public section

/-! Finite conditional uniformity of triangle-removal priorities. -/

namespace JSP960.RemovalPriorityLaw

open TerminalInvariants RemovalProcess

private theorem eligible_mono {g : Graph} {s t : Offer}
    (h : Eligible (removeOffer g s) t) : Eligible g t :=
  eligible_iff_edges.mpr fun e he => mem_of_mem_remove (eligible_iff_edges.mp h e he)

/-- The graph reconstructed from the accepted history, with no rejected offers. -/
def replay : Graph → List Offer → Graph
  | g, [] => g
  | g, t :: ts => replay (removeOffer g t) ts

theorem eligible_of_replay {g : Graph} {ts : List Offer} {u : Offer}
    (h : Eligible (replay g ts) u) : Eligible g u := by
  induction ts generalizing g with
  | nil => exact h
  | cons t ts ih => exact eligible_mono (ih h)

theorem live_not_in_history {g : Graph} (hg : g.Nodup) {ts : List Offer} {u : Offer}
    (h : Eligible (replay g ts) u) : u ∉ ts := by
  induction ts generalizing g with
  | nil => simp
  | cons t ts ih =>
    intro hm
    rcases List.mem_cons.mp hm with rfl | hm
    · have hu : Eligible (removeOffer g u) u := eligible_of_replay h
      exact not_mem_remove_of_touched hg
        (show (u.a,u.b) ∈ u.edges by simp [Offer.edges]) hu.1
    · exact ih (remove_nodup hg t) h hm

/-- This order produces the prescribed accepted history and then accepts `u`.
    Rejected offers before the next acceptance are unobserved. -/
def nextAfter (g : Graph) (hist : List Offer) (u : Offer) : List Offer → Prop
  | [] => False
  | t :: ts =>
    if Eligible g t then
      match hist with
      | [] => t = u
      | v :: vs => t = v ∧ nextAfter (removeOffer g t) vs u ts
    else nextAfter g hist u ts

theorem nextAfter_scan (g : Graph) (hist : List Offer) (u : Offer) (order : List Offer) :
    nextAfter g hist u order ↔
      ((scan g order).2.take (hist.length + 1)) = hist ++ [u] := by
  induction order generalizing g hist with
  | nil => simp [nextAfter, scan]
  | cons t ts ih =>
    by_cases ht : Eligible g t
    · cases hist <;> simp [nextAfter, scan, ht, ih, Nat.add_assoc]
    · simp [nextAfter, scan, ht, ih]

noncomputable local instance : DecidableEq Offer := Classical.decEq Offer

private theorem eligible_swap {g : Graph} {x y : Offer}
    (hx : Eligible g x) (hy : Eligible g y) (t : Offer) :
    Eligible g ((Equiv.swap x y) t) ↔ Eligible g t := by
  by_cases htx : t = x
  · subst t; simp [hx, hy]
  by_cases hty : t = y
  · subst t; simp [hx, hy]
  rw [Equiv.swap_apply_of_ne_of_ne htx hty]

private theorem nextAfter_swap {g : Graph} (hg : g.Nodup) {hist : List Offer}
    {x y : Offer} (hx : Eligible (replay g hist) x) (hy : Eligible (replay g hist) y)
    {order : List Offer} (h : nextAfter g hist x order) :
    nextAfter g hist y (order.map (Equiv.swap x y)) := by
  induction order generalizing g hist with
  | nil => exact h
  | cons t ts ih =>
    have hs := eligible_swap (eligible_of_replay hx) (eligible_of_replay hy) t
    by_cases ht : Eligible g t
    · have ht' := hs.mpr ht
      cases hist with
      | nil =>
        have hx' : t = x := by simpa [nextAfter, ht] using h
        simp [nextAfter, hx', eligible_of_replay hy]
      | cons v vs =>
        have he : t = v ∧ nextAfter (removeOffer g t) vs x ts := by
          simpa [nextAfter, ht] using h
        obtain ⟨rfl, htail⟩ := he
        have htx : t ≠ x := by
          rintro rfl
          exact live_not_in_history hg hx (by simp)
        have hty : t ≠ y := by
          rintro rfl
          exact live_not_in_history hg hy (by simp)
        have heq := Equiv.swap_apply_of_ne_of_ne htx hty
        simpa [nextAfter, List.map_cons, heq, ht] using
          ih (remove_nodup hg t) (hist := vs) hx hy htail
    · have hnot : ¬Eligible g ((Equiv.swap x y) t) := fun hh => ht (hs.mp hh)
      simpa [nextAfter, hnot] using
        ih hg hx hy (by simpa [nextAfter, ht] using h)

private theorem swapList_twice (x y : Offer) (xs : List Offer) :
    (xs.map (Equiv.swap x y)).map (Equiv.swap x y) = xs := by
  rw [List.map_map]
  have h : (⇑(Equiv.swap x y) ∘ ⇑(Equiv.swap x y)) = id := by
    funext t
    exact Equiv.swap_apply_self x y t
  simp [h]

private theorem swapList_perm {book order : List Offer} (hb : book.Nodup)
    (ho : order.Perm book) {x y : Offer} (hx : x ∈ book) (hy : y ∈ book) :
    (order.map (Equiv.swap x y)).Perm book := by
  apply (List.perm_ext_iff_of_nodup ?_ hb).2
  · intro t
    have ht (i : Offer) : (Equiv.swap x y) i ∈ book ↔ i ∈ book := by
      by_cases hix : i = x
      · subst i; simp [hx, hy]
      by_cases hiy : i = y
      · subst i; simp [hx, hy]
      rw [Equiv.swap_apply_of_ne_of_ne hix hiy]
    constructor
    · intro hm
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hm
      exact (ht i).2 (ho.mem_iff.mp hi)
    · intro hm
      exact List.mem_map.mpr
        ⟨(Equiv.swap x y) t, ho.mem_iff.mpr ((ht t).2 hm), Equiv.swap_apply_self x y t⟩
  · exact (ho.symm.nodup hb).map (Equiv.swap x y).injective

noncomputable def priorityFiber (book : List Offer) (g : Graph)
    (hist : List Offer) (u : Offer) : Finset (List Offer) := by
  classical
  exact book.permutations.toFinset.filter (nextAfter g hist u)

private theorem mem_priorityFiber {book order : List Offer} {g : Graph}
    {hist : List Offer} {u : Offer} :
    order ∈ priorityFiber book g hist u ↔ order.Perm book ∧ nextAfter g hist u order := by
  classical
  simp [priorityFiber, List.mem_permutations]

/-- All possible next live offers have exactly equal conditional weight under
    uniform priorities, even when conditioning on the entire accepted history. -/
theorem nextAfter_uniform (book : List Offer) (hb : book.Nodup) (g : Graph) (hg : g.Nodup)
    (hist : List Offer) {x y : Offer} (hx0 : x ∈ book) (hy0 : y ∈ book)
    (hx : Eligible (replay g hist) x) (hy : Eligible (replay g hist) y) :
    (priorityFiber book g hist x).card = (priorityFiber book g hist y).card := by
  classical
  let f (xs : List Offer) := xs.map (Equiv.swap x y)
  refine Finset.card_bij' (fun xs _ => f xs) (fun xs _ => f xs) ?_ ?_ ?_ ?_
  · intro xs hs
    obtain ⟨hp, hn⟩ := mem_priorityFiber.mp hs
    exact mem_priorityFiber.mpr ⟨swapList_perm hb hp hx0 hy0, nextAfter_swap hg hx hy hn⟩
  · intro xs hs
    obtain ⟨hp, hn⟩ := mem_priorityFiber.mp hs
    have hsymm : (Equiv.swap y x : Equiv.Perm Offer) = Equiv.swap x y := Equiv.swap_comm y x
    exact mem_priorityFiber.mpr
      ⟨swapList_perm hb hp hx0 hy0, by simpa only [hsymm] using nextAfter_swap hg hy hx hn⟩
  · intro xs _
    exact swapList_twice x y xs
  · intro xs _
    exact swapList_twice x y xs


theorem nextAfter_support {g : Graph} {hist order : List Offer} {u : Offer}
    (hn : nextAfter g hist u order) : u ∈ order ∧ Eligible (replay g hist) u := by
  induction order generalizing g hist with
  | nil => exact False.elim hn
  | cons t ts ih =>
    by_cases ht : Eligible g t
    · cases hist with
      | nil =>
        have h : t = u := by simpa [nextAfter, ht] using hn
        subst u
        exact ⟨by simp, ht⟩
      | cons v vs =>
        have h : t = v ∧ nextAfter (removeOffer g t) vs u ts := by
          simpa [nextAfter, ht] using hn
        rcases h with ⟨rfl, h⟩
        exact ⟨List.mem_cons_of_mem _ (ih h).1, (ih h).2⟩
    · have h : nextAfter g hist u ts := by simpa [nextAfter, ht] using hn
      exact ⟨List.mem_cons_of_mem _ (ih h).1, (ih h).2⟩

theorem nextAfter_exists_of_live {g : Graph} (hg : g.Nodup) {hist order : List Offer}
    (hh : (scan g order).2.take hist.length = hist) {x : Offer} (hx : x ∈ order)
    (hl : Eligible (replay g hist) x) : ∃ u, nextAfter g hist u order := by
  induction order generalizing g hist with
  | nil => simp at hx
  | cons t ts ih =>
    by_cases ht : Eligible g t
    · cases hist with
      | nil => exact ⟨t, by simp [nextAfter, ht]⟩
      | cons v vs =>
        have hh' : t = v ∧ (scan (removeOffer g t) ts).2.take vs.length = vs := by
          simpa [scan, ht] using hh
        rcases hh' with ⟨rfl, hh'⟩
        have hx' : x ∈ ts := by
          rcases List.mem_cons.mp hx with h | h
          · exact False.elim (live_not_in_history hg hl (by simp [h]))
          · exact h
        obtain ⟨u, hu⟩ := ih (remove_nodup hg t) hh' hx' hl
        exact ⟨u, by simp [nextAfter, ht, hu]⟩
    · have hx' : x ∈ ts := by
        rcases List.mem_cons.mp hx with h | h
        · exact False.elim (ht (h ▸ eligible_of_replay hl))
        · exact h
      have hh' : (scan g ts).2.take hist.length = hist := by simpa [scan, ht] using hh
      obtain ⟨u, hu⟩ := ih hg hh' hx' hl
      exact ⟨u, by simp [nextAfter, ht, hu]⟩

noncomputable def liveOffers (book : List Offer) (g : Graph) : Finset Offer := by
  classical
  exact book.toFinset.filter (Eligible g)

noncomputable def historyFiber (book : List Offer) (g : Graph) (hist : List Offer) :
    Finset (List Offer) := by
  classical
  exact book.permutations.toFinset.filter (fun order => (scan g order).2.take hist.length = hist)

private theorem mem_liveOffers {book : List Offer} {g : Graph} {u : Offer} :
    u ∈ liveOffers book g ↔ u ∈ book ∧ Eligible g u := by
  classical
  simp [liveOffers]

private theorem mem_historyFiber {book order : List Offer} {g : Graph} {hist : List Offer} :
    order ∈ historyFiber book g hist ↔
      order.Perm book ∧ (scan g order).2.take hist.length = hist := by
  classical
  simp [historyFiber, List.mem_permutations]

/-- Exact integer normalization of the conditional law. For a history of
    positive weight, dividing by its cardinality gives conditional probability
    `1 / #liveOffers` for each live offer of the original book. -/
theorem nextAfter_card_mul_eq_history (book : List Offer) (hb : book.Nodup)
    (g : Graph) (hg : g.Nodup) (hist : List Offer) {x : Offer}
    (hx : x ∈ liveOffers book (replay g hist)) :
    (liveOffers book (replay g hist)).card * (priorityFiber book g hist x).card =
      (historyFiber book g hist).card := by
  classical
  obtain ⟨hx0, hxl⟩ := mem_liveOffers.mp hx
  have hdisj : (↑(liveOffers book (replay g hist)) : Set Offer).PairwiseDisjoint
        (priorityFiber book g hist) := by
    intro u _ v _ huv
    refine Finset.disjoint_left.mpr fun order hu hv => huv ?_
    have he := ((nextAfter_scan ..).mp (mem_priorityFiber.mp hu).2).symm.trans
      ((nextAfter_scan ..).mp (mem_priorityFiber.mp hv).2)
    exact List.cons.inj (List.append_cancel_left he) |>.1
  have hpart :
      (liveOffers book (replay g hist)).biUnion (priorityFiber book g hist) =
        historyFiber book g hist := by
    ext order
    simp only [Finset.mem_biUnion]
    constructor
    · rintro ⟨u, _, hu⟩
      obtain ⟨hp, hn⟩ := mem_priorityFiber.mp hu
      have he := (nextAfter_scan ..).mp hn
      refine mem_historyFiber.mpr ⟨hp, ?_⟩
      have hh := congrArg (List.take hist.length) he
      simpa [List.take_take, List.take_append_of_le_length] using hh
    · intro h
      obtain ⟨hp, hh⟩ := mem_historyFiber.mp h
      obtain ⟨u, hn⟩ := nextAfter_exists_of_live hg hh (hp.mem_iff.mpr hx0) hxl
      obtain ⟨hu0, hul⟩ := nextAfter_support hn
      exact ⟨u, mem_liveOffers.mpr ⟨hp.mem_iff.mp hu0, hul⟩, mem_priorityFiber.mpr ⟨hp, hn⟩⟩
  rw [← hpart, Finset.card_biUnion hdisj]
  symm
  exact Finset.sum_const_nat fun u hu =>
    nextAfter_uniform book hb g hg hist (mem_liveOffers.mp hu).1 hx0
      (mem_liveOffers.mp hu).2 hxl


/-- The next-offer fiber is exactly the accepted-history fiber with one
    more deletion appended, so the one-step identities iterate on histories. -/
theorem historyFiber_snoc (book : List Offer) (g : Graph) (hist : List Offer) (u : Offer) :
    historyFiber book g (hist ++ [u]) = priorityFiber book g hist u := by
  ext order
  rw [mem_historyFiber, mem_priorityFiber, nextAfter_scan]
  simp

theorem replay_scan (g : Graph) (order : List Offer) :
    replay g (scan g order).2 = (scan g order).1 := by
  induction order generalizing g with
  | nil => rfl
  | cons t ts ih =>
    by_cases ht : Eligible g t
    · simpa [scan, ht, replay] using ih (removeOffer g t)
    · simpa [scan, ht] using ih g

theorem mem_liveOffers_of_complete {book : List Offer} {g : Graph} {hist : List Offer}
    (hbook : ∀ t, Eligible g t → t ∈ book) {u : Offer}
    (hu : Eligible (replay g hist) u) :
    u ∈ liveOffers book (replay g hist) :=
  mem_liveOffers.mpr ⟨hbook u (eligible_of_replay hu), hu⟩

/-- On any accepted history with a next live offer, its conditional weight
    equals the reciprocal live-offer count, in exact integer cross-multiplied
    form for the histories before and after that offer. -/
theorem accepted_history_step (book : List Offer) (hb : book.Nodup) (g : Graph)
    (hg : g.Nodup) (hbook : ∀ t, Eligible g t → t ∈ book)
    (hist : List Offer) {u : Offer} (hu : Eligible (replay g hist) u) :
    (liveOffers book (replay g hist)).card * (historyFiber book g (hist ++ [u])).card =
      (historyFiber book g hist).card := by
  rw [historyFiber_snoc]
  exact nextAfter_card_mul_eq_history book hb g hg hist (mem_liveOffers_of_complete hbook hu)

end JSP960.RemovalPriorityLaw
