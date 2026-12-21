module

public import BookJointSurvivalNativePair
@[expose] public section

/-! The earlier-cutoff paired replay is literally a prefix of the
original call's read/entry timeline. Each reached call itself occurs as
an actual contiguous block of the full canonical chronological book. -/

namespace JSP960.BookJointSurvival.Timeline
open InvocationProgram
variable {O C V : Type*} [LinearOrder V]

theorem ordered_pairwise (get : O → V) (xs : List O) :
    (ordered get xs).Pairwise (fun a b => a.2 ≤ b.2) := by
  have hTr : ∀ a b c : O×V, decide (a.2 ≤ b.2) → decide (b.2 ≤ c.2) →
      decide (a.2 ≤ c.2) := by
    simp only [decide_eq_true_eq]
    exact fun _ _ _ => le_trans
  have hTot : ∀ a b : O×V, (decide (a.2 ≤ b.2) || decide (b.2 ≤ a.2)) = true := by
    simp only [Bool.or_eq_true,decide_eq_true_eq]
    exact fun _ _ => le_total ..
  simpa [ordered] using List.pairwise_mergeSort hTr hTot (xs.map fun o => (o,get o))

theorem timedBatch_nil_of_no_before (rc : O → V → List (Action C O) × Bool)
    (c : C) (s : V) (xs : List (O×V)) (h : ∀ p ∈ xs, s ≤ p.2) :
    timedBatch rc c s xs = ([],true) := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    rcases p with ⟨o,v⟩
    have hn := not_lt_of_ge (h (o,v) List.mem_cons_self)
    exact (by simpa [timedBatch,hn] using ih (fun q hq => h q (List.mem_cons_of_mem _ hq)))

theorem timedBatch_lower_prefix (rc : O → V → List (Action C O) × Bool)
    (c : C) (s t : V) (hst : s ≤ t) (xs : List (O×V))
    (hSorted : xs.Pairwise (fun a b => a.2 ≤ b.2)) :
    (timedBatch rc c s xs).1 <+: (timedBatch rc c t xs).1 := by
  induction xs with
  | nil => exact List.prefix_rfl
  | cons p xs ih =>
    rcases p with ⟨o,v⟩
    by_cases hs : v < s
    · have ht := hs.trans_le hst
      have hTail := ih (List.pairwise_cons.mp hSorted).2
      cases hb : (rc o v).2
      · obtain ⟨zs,hz⟩ := hTail
        refine ⟨zs,?_⟩
        simp only [timedBatch,hs,ht,ite_true,hb,Bool.false_eq_true,ite_false]
        rw [List.cons_append,List.append_assoc,hz]
      · simp [timedBatch,hs,ht,hb]
    · have hNo : ∀ p ∈ (o,v)::xs, s ≤ p.2 := by
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact le_of_not_gt hs
        · exact (le_of_not_gt hs).trans ((List.pairwise_cons.mp hSorted).1 _ hp)
      rw [timedBatch_nil_of_no_before rc c s _ hNo]
      exact List.nil_prefix

theorem timed_lower_prefix (get : O → V) (catalog : C → List O) (next : O → C)
    (fuel : ℕ) (c : C) (s t : V) (h : s ≤ t) :
    (timed get catalog next fuel c s).1 <+: (timed get catalog next fuel c t).1 := by
  cases fuel with
  | zero => exact List.prefix_rfl
  | succ j =>
    have hh := timedBatch_lower_prefix (fun o v => timed get catalog next j (next o) v)
      c s t h (ordered get (catalog c)) (ordered_pairwise get (catalog c))
    obtain ⟨zs,he⟩ := hh
    exact ⟨zs,by simp only [timed,List.append_assoc,he]⟩

/-- Source of a named invocation in one chronological batch: it is
either immediate, or in an actual child block which occurs contiguously
after the recorded entrance. -/
theorem invocation_in_timedBatch (rc : O → V → List (Action C O) × Bool)
    (c : C) (t : V) (xs : List (O×V)) {d : C} {o : O}
    (h : Action.invoke d o ∈ (timedBatch rc c t xs).1) :
    (d = c ∧ ∃ v, (o,v) ∈ xs ∧ v < t) ∨
      ∃ p ∈ xs, p.2 < t ∧ Action.invoke d o ∈ (rc p.1 p.2).1 ∧
        ∃ early late, (timedBatch rc c t xs).1 = early ++ (rc p.1 p.2).1 ++ late := by
  induction xs with
  | nil => simp [timedBatch] at h
  | cons a xs ih =>
    rcases a with ⟨a,s⟩
    by_cases hs : s < t
    · cases hb : (rc a s).2
      · simp only [timedBatch,hs,ite_true,hb,Bool.false_eq_true,ite_false,
          List.mem_cons,List.mem_append] at h
        rcases h with h | h | h
        · obtain ⟨rfl,rfl⟩ := Action.invoke.inj h
          exact Or.inl ⟨rfl,s,List.mem_cons_self,hs⟩
        · exact Or.inr ⟨(a,s),List.mem_cons_self,hs,h,[Action.invoke c a],(timedBatch rc c t xs).1,
            by simp [timedBatch,hs,hb]⟩
        · rcases ih h with ⟨he,v,hv,ht⟩ | ⟨q,hq,ht,hEv,u,v,he⟩
          · exact Or.inl ⟨he,v,List.mem_cons_of_mem _ hv,ht⟩
          · exact Or.inr ⟨q,List.mem_cons_of_mem _ hq,ht,hEv,
              Action.invoke c a :: ((rc a s).1++u),v,by
                simp only [timedBatch,hs,ite_true,hb,Bool.false_eq_true,ite_false,he,
                  List.cons_append,List.append_assoc]⟩
      · simp only [timedBatch,hs,ite_true,hb,List.mem_cons] at h
        rcases h with h | h
        · obtain ⟨rfl,rfl⟩ := Action.invoke.inj h
          exact Or.inl ⟨rfl,s,List.mem_cons_self,hs⟩
        · exact Or.inr ⟨(a,s),List.mem_cons_self,hs,h,[Action.invoke c a],[],
            by simp [timedBatch,hs,hb]⟩
    · have h' : Action.invoke d o ∈ (timedBatch rc c t xs).1 := by simpa [timedBatch,hs] using h
      rcases ih h' with ⟨he,v,hv,ht⟩ | ⟨q,hq,ht,hEv,u,v,he⟩
      · exact Or.inl ⟨he,v,List.mem_cons_of_mem _ hv,ht⟩
      · exact Or.inr ⟨q,List.mem_cons_of_mem _ hq,ht,hEv,u,v,by simpa [timedBatch,hs] using he⟩

theorem timed_invocation_local_block
    (get : O → V) (catalog : C → List O) (next : O → C)
    (fuel : ℕ) (c : C) (t : V) {d : C} {o : O}
    (h : Action.invoke d o ∈ (timed get catalog next fuel c t).1) :
    ∃ j ≤ fuel, ∃ s : V, get o < s ∧ o ∈ catalog d ∧
      ∃ early late, (timed get catalog next fuel c t).1 =
        early ++ (timed get catalog next j d s).1 ++ late := by
  induction fuel generalizing c t with
  | zero => simp [timed] at h
  | succ j ih =>
    let ord := ordered get (catalog c)
    let rc := fun o v => timed get catalog next j (next o) v
    have hN : Action.invoke d o ∈ (timedBatch rc c t ord).1 := by
      change Action.invoke d o ∈ (catalog c).map (Action.read c)++(timedBatch rc c t ord).1 at h
      rcases List.mem_append.mp h with hh | hh
      · obtain ⟨z,_,he⟩ := List.mem_map.mp hh
        cases he
      · exact hh
    rcases invocation_in_timedBatch rc c t ord hN with ⟨rfl,v,hv,ht⟩ | ⟨p,hp,_,hm,u,w,he⟩
    · have hV : v = get o := by
        have hh := (List.mergeSort_perm (catalog d |>.map (fun o => (o,get o)))
          (fun a b => decide (a.2 ≤ b.2))).mem_iff.mp hv
        obtain ⟨o',_,hq⟩ := List.mem_map.mp hh
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj hq
        rfl
      exact ⟨j+1,le_rfl,t,hV ▸ ht,fst_mem_of_ordered hv,[],[],by simp⟩
    · obtain ⟨j',hj,s,hs,hCat,u',w',hh⟩ := ih (next p.1) p.2 hm
      refine ⟨j',Nat.le_trans hj (Nat.le_succ j),s,hs,hCat,(catalog c).map (Action.read c)++u++u',
        w'++w,?_⟩
      change (catalog c).map (Action.read c)++(timedBatch rc c t ord).1 = _
      rw [he]
      dsimp [rc]
      rw [hh]
      simp only [List.append_assoc]

theorem timedBook_local_block
    (get : O → V) (catalog : C → List O) (next : O → C)
    (fuel : ℕ) (t : V) (cs : List C) {d : C} {o : O}
    (h : Action.invoke d o ∈ (timedBook get catalog next fuel t cs).1) :
    ∃ j ≤ fuel, ∃ s : V, get o < s ∧ o ∈ catalog d ∧
      ∃ early late, (timedBook get catalog next fuel t cs).1 =
        early ++ (timed get catalog next j d s).1 ++ late := by
  induction cs with
  | nil => simp [timedBook] at h
  | cons c cs ih =>
    cases hb : (timed get catalog next fuel c t).2
    · obtain ⟨j,hj,s,hs,ho,u,v,he⟩ := timed_invocation_local_block get catalog next fuel c t
        (by simpa [timedBook,hb] using h)
      exact ⟨j,hj,s,hs,ho,u,v,by simpa [timedBook,hb] using he⟩
    · simp only [timedBook,hb,ite_true,List.mem_append] at h
      rcases h with h | h
      · obtain ⟨j,hj,s,hs,ho,u,v,he⟩ := timed_invocation_local_block get catalog next fuel c t h
        exact ⟨j,hj,s,hs,ho,u,v++(timedBook get catalog next fuel t cs).1,
          by simp only [timedBook,hb,ite_true,he,List.append_assoc]⟩
      · obtain ⟨j,hj,s,hs,ho,u,v,he⟩ := ih h
        exact ⟨j,hj,s,hs,ho,(timed get catalog next fuel c t).1++u,v,
          by simp only [timedBook,hb,ite_true,he,List.append_assoc]⟩

end JSP960.BookJointSurvival.Timeline
