module

public import BookSingleSurvivalVisits
@[expose] public section

/-!
# A canonical physical call is not entered twice at a logical address

This is distinct from real-triangle no-repeat. The latter can fail even
when the logical events in this file are unique.
-/

namespace JSP960.BookSingleSurvival.VisitUnique
open TerminalInvariants RemovalProcess Catalog Visits
open scoped List
universe u v
noncomputable section

variable {O : Type u} {V : Type v} [LinearOrder V]

private theorem orderedVisits_nodup
    (call : O → V → List (Event O) × Bool) (t : V) (ord : List (O × V))
    (hord : ord.Nodup)
    (hchild : ∀ p ∈ ord, p.2 < t → (.enter p.1 :: (call p.1 p.2).1).Nodup)
    (hdis : ∀ p ∈ ord, ∀ q ∈ ord, p ≠ q → p.2 < t → q.2 < t →
      (.enter p.1 :: (call p.1 p.2).1).Disjoint (.enter q.1 :: (call q.1 q.2).1)) :
    (orderedVisits call t ord).1.Nodup := by
  induction ord with
  | nil => simp [orderedVisits]
  | cons p rest ih =>
    rcases p with ⟨a,b⟩
    obtain ⟨hnot, hRest⟩ := List.nodup_cons.mp hord
    have hhrest := ih hRest
      (fun p hp => hchild p (List.mem_cons_of_mem _ hp))
      (fun p hp q hq => hdis p (List.mem_cons_of_mem _ hp) q (List.mem_cons_of_mem _ hq))
    by_cases hlt : b < t
    · have hsingle := hchild (a,b) List.mem_cons_self hlt
      cases hb : (call a b).2
      · simp only [orderedVisits, hlt, ite_true, hb, Bool.false_eq_true, ite_false]
        apply hsingle.append hhrest
        refine List.disjoint_left.mpr ?_
        intro e he he'
        obtain ⟨q,hq,hqLt,hqEv⟩ := orderedVisits_event_origin call t rest e he'
        have hqMem : e ∈ (.enter q.1 :: (call q.1 q.2).1) := by
          rcases hqEv with rfl | ⟨hh,_⟩
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ hh
        exact (List.disjoint_left.mp (hdis (a,b) List.mem_cons_self q
          (List.mem_cons_of_mem _ hq) (fun heq => hnot (heq.symm ▸ hq)) hlt hqLt) he) hqMem
      · simpa only [orderedVisits, hlt, ite_true, hb] using hsingle
    · simpa only [orderedVisits, hlt, ite_false] using hhrest

variable {Root : Type u} {g : Graph} {os : List Offer} {L : Nat}

private theorem catalog_nodup (c : Call Root g os L) : (catalog c).Nodup := by
  classical
  unfold catalog
  exact ((Finset.nodup_toList _).filter _).map (fun _ _ h => congrArg Prod.snd h)

private theorem taggedHistory (c : Call Root g os L) (fuel : Nat) (t : V)
    (get : Address Root g os L → V) {e : Event (Address Root g os L)}
    (hab : fuel + c.history.back.length ≤ L + 1)
    (he : e ∈ (canonicalVisits c fuel t get).1) :
    ∃ q : List (OfferType os), q.length < fuel ∧
      e.address.1.history.back = q.reverse ++ c.history.back := by
  obtain ⟨q,hq,hcall,_,_⟩ := event_has_entered_ancestry c fuel t get e he
  exact ⟨q, hq, by rw [hcall, follow_history _ _ (by omega)]⟩

private theorem child_hist (c : Call Root g os L) (o : Address Root g os L)
    (ho : o ∈ catalog c) (hd : c.history.back.length < L) :
    (nextCall o).history.back = o.2 :: c.history.back := by
  have hown : o.1 = c := (catalog_mem.mp ho).1
  rw [← hown] at hd ⊢
  exact History.push_back_of_lt _ _ hd

theorem canonicalVisits_nodup (c : Call Root g os L) (fuel : Nat) (t : V)
    (get : Address Root g os L → V) (hab : fuel + c.history.back.length ≤ L+1) :
    (canonicalVisits c fuel t get).1.Nodup := by
  classical
  induction fuel generalizing c t with
  | zero => simp [canonicalVisits, scannerVisits]
  | succ j ih =>
    let ord := ((catalog c).map (fun o => (o, get o))).mergeSort
      (fun x y => decide (x.2 ≤ y.2))
    let call := fun o v => canonicalVisits (nextCall o) j v get
    have hperm : ord.Perm ((catalog c).map (fun o => (o, get o))) :=
      List.mergeSort_perm _ _
    have hcat (p : Address Root g os L × V) (hp : p ∈ ord) :
        p.1 ∈ catalog c ∧ p.2 = get p.1 := by
      obtain ⟨o, ho, he⟩ := List.mem_map.mp (hperm.mem_iff.mp hp)
      rw [← he]
      exact ⟨ho,rfl⟩
    have hown (p : Address Root g os L × V) (hp : p ∈ ord) : p.1.1 = c :=
      (catalog_mem.mp (hcat p hp).1).1
    have hd : j > 0 → c.history.back.length < L := by omega
    have hdesc (p : Address Root g os L × V) (hp : p ∈ ord)
        (e : Event (Address Root g os L)) (he : e ∈ (call p.1 p.2).1) :
        ∃ q : List (OfferType os), e.address.1.history.back =
          q ++ (p.1.2 :: c.history.back) := by
      have hj : 0 < j := by
        by_contra! hh
        have h0 : j = 0 := by omega
        simp [call, h0, canonicalVisits, scannerVisits] at he
      have hh := child_hist c p.1 (hcat p hp).1 (hd hj)
      obtain ⟨q,_,hq⟩ := taggedHistory (nextCall p.1) j p.2 get (by
        rw [hh]; simp; omega) he
      exact ⟨q.reverse, hq.trans (by rw [hh])⟩
    have hdiff (p : Address Root g os L × V) (hp : p ∈ ord)
        (e : Event (Address Root g os L)) (he : e ∈ (call p.1 p.2).1) :
        e.address.1.history.back ≠ c.history.back := by
      obtain ⟨q,hq⟩ := hdesc p hp e he
      intro heq
      have hl := congrArg List.length (hq.symm.trans heq)
      simp at hl
      omega
    have hs : (orderedVisits call t ord).1.Nodup := by
      apply orderedVisits_nodup
      · exact hperm.nodup_iff.mpr ((catalog_nodup c).map (fun _ _ h => congrArg Prod.fst h))
      · intro p hp _
        apply List.nodup_cons.mpr
        refine ⟨fun he => hdiff p hp (.enter p.1) he (by simp only [Event.address, hown p hp]), ?_⟩
        by_cases hj : 0 < j
        · apply ih
          rw [child_hist c p.1 (hcat p hp).1 (hd hj)]
          simp
          omega
        · have h0 : j = 0 := by omega
          simp [call, h0, canonicalVisits, scannerVisits]
      · intro p hp q hq hne _ _
        refine List.disjoint_left.mpr ?_
        intro e he hf
        rcases List.mem_cons.mp he with he | he <;> rcases List.mem_cons.mp hf with hf | hf
        · have heq : p.1 = q.1 := Event.enter.inj (he.symm.trans hf)
          exact hne (Prod.ext heq ((hcat p hp).2.trans ((congrArg get heq).trans (hcat q hq).2.symm)))
        · subst e
          exact hdiff q hq (.enter p.1) hf (by simp only [Event.address, hown p hp])
        · subst e
          exact hdiff p hp (.enter q.1) he (by simp only [Event.address, hown q hq])
        · obtain ⟨a,ha⟩ := hdesc p hp e he
          obtain ⟨b,hb⟩ := hdesc q hq e hf
          have hEq := List.append_cancel_right (show (a ++ [p.1.2]) ++ c.history.back =
            (b ++ [q.1.2]) ++ c.history.back by simpa [List.append_assoc] using ha.symm.trans hb)
          have hT : p.1.2 = q.1.2 := by
            have ht := congrArg (fun s : List (OfferType os) => s.reverse.head?) hEq
            simpa using ht
          have heq : p.1 = q.1 := Prod.ext ((hown p hp).trans (hown q hq).symm) hT
          exact hne (Prod.ext heq ((hcat p hp).2.trans ((congrArg get heq).trans (hcat q hq).2.symm)))
    change ((catalog c).map Event.read ++ (orderedVisits call t ord).1).Nodup
    apply List.Nodup.append ((catalog_nodup c).map (fun _ _ h => Event.read.inj h)) hs
    refine List.disjoint_left.mpr ?_
    intro e he hf
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
    obtain ⟨p,hp,_,hm⟩ := orderedVisits_event_origin call t ord (.read a) hf
    rcases hm with h | ⟨h,_⟩
    · cases h
    · have hown' : a.1 = c := (catalog_mem.mp ha).1
      exact hdiff p hp (.read a) h (by simp only [Event.address,hown'])

/-- In the exact transcript, each child visit comes after a raw
read of that address. No distinct-address chronology is inferred merely
from clock values. -/
theorem canonical_entry_has_prior_read (c : Call Root g os L) (fuel : Nat) (t : V)
    (get : Address Root g os L → V) (o : Address Root g os L)
    (ho : .enter o ∈ (canonicalVisits c fuel t get).1) :
    [.read o, .enter o] <+ (canonicalVisits c fuel t get).1 := by
  induction fuel generalizing c t with
  | zero => simp [canonicalVisits, scannerVisits] at ho
  | succ j ih =>
    let ord := ((catalog c).map (fun o => (o, get o))).mergeSort
      (fun x y => decide (x.2 ≤ y.2))
    let call := fun a v => canonicalVisits (nextCall a) j v get
    have hp : .enter o ∈ (orderedVisits call t ord).1 := by
      change .enter o ∈ (catalog c).map Event.read ++ (orderedVisits call t ord).1 at ho
      rcases List.mem_append.mp ho with h | h
      · obtain ⟨a, _, ha⟩ := List.mem_map.mp h
        cases ha
      · exact h
    obtain ⟨p,hp',_,h⟩ := orderedVisits_event_origin call t ord (.enter o) hp
    change [.read o, .enter o] <+ (catalog c).map Event.read ++ (orderedVisits call t ord).1
    rcases h with h | ⟨h, hsub⟩
    · have heq := Event.enter.inj h
      have hperm : ord.Perm ((catalog c).map (fun a => (a, get a))) := List.mergeSort_perm _ _
      obtain ⟨a,ha,hpEq⟩ := List.mem_map.mp (hperm.mem_iff.mp hp')
      have hoa : a = o := (congrArg Prod.fst hpEq).trans heq.symm
      subst a
      exact (List.singleton_sublist.mpr (List.mem_map.mpr ⟨o,ha,rfl⟩)).append
        (List.singleton_sublist.mpr hp)
    · exact ((ih (nextCall p.1) p.2 h).trans
        ((List.sublist_cons_self _ _).trans hsub)).trans (List.sublist_append_right _ _)

/-- Every event seen in a replay retains the starting root identity,
including a child whose candidate list is empty. -/
theorem event_root (c : Call Root g os L) (fuel : Nat) (t : V)
    (get : Address Root g os L → V) (e : Event (Address Root g os L))
    (he : e ∈ (canonicalVisits c fuel t get).1) : e.address.1.root = c.root := by
  obtain ⟨q,_,hh,_,_⟩ := event_has_entered_ancestry c fuel t get e he
  rw [hh, follow_root]

theorem two_canonical_replays_nodup (c d : Call Root g os L)
    (fuel : Nat) (t u : V) (get : Address Root g os L → V)
    (hab : fuel + c.history.back.length ≤ L+1)
    (hbd : fuel + d.history.back.length ≤ L+1)
    (hroot : c.root ≠ d.root) :
    ((canonicalVisits c fuel t get).1 ++ (canonicalVisits d fuel u get).1).Nodup := by
  refine (canonicalVisits_nodup c fuel t get hab).append
    (canonicalVisits_nodup d fuel u get hbd) (List.disjoint_left.mpr ?_)
  intro e he hf
  exact hroot ((event_root c fuel t get e he).symm.trans (event_root d fuel u get e hf))

end
end JSP960.BookSingleSurvival.VisitUnique
