module

public import BookJointSurvivalEarlierBlock
@[expose] public section

/-! Every selected genuine entry admits an earlier-cutoff assay whose
whole action trace occurs before that entry in the original book. -/
namespace JSP960.BookJointSurvival.Timeline
open InvocationProgram
variable {O C V : Type*} [LinearOrder V]

def Captured (rc : O → V → List (Action C O) × Bool)
    (c : C) (t : V) (xs : List (O×V)) (o : O) (s : V) : Prop :=
  s < t ∧ (o,s) ∈ xs ∧ (timedBatch rc c s xs).2 = true ∧
    ∃ gap post, (timedBatch rc c t xs).1 =
      (timedBatch rc c s xs).1++gap++Action.invoke c o::post

theorem timedBatch_capture_or_descendant
    (rc : O → V → List (Action C O) × Bool)
    (c : C) (t : V) (xs : List (O×V)) (hOrder : xs.Pairwise (fun a b => a.2 ≤ b.2))
    {d : C} {o : O} (h : Action.invoke d o ∈ (timedBatch rc c t xs).1) :
    (d = c ∧ ∃ s, Captured rc c t xs o s) ∨
      ∃ p ∈ xs, p.2 < t ∧ Action.invoke d o ∈ (rc p.1 p.2).1 ∧
        ∃ early late, (timedBatch rc c t xs).1 = early ++ (rc p.1 p.2).1 ++ late := by
  induction xs with
  | nil => simp [timedBatch] at h
  | cons a xs ih =>
    rcases a with ⟨a,v⟩
    have hSorted := (List.pairwise_cons.mp hOrder).2
    have hLow (x : O×V) (hx : x ∈ xs) : v ≤ x.2 := (List.pairwise_cons.mp hOrder).1 x hx
    have he := timedBatch_nil_of_no_before rc c v ((a,v)::xs) (by
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hm
      · exact le_rfl
      · exact hLow p hm)
    by_cases hv : v < t
    · cases hb : (rc a v).2
      · simp only [timedBatch,hv,ite_true,hb,Bool.false_eq_true,ite_false,
          List.mem_cons,List.mem_append] at h
        rcases h with h | h | h
        · obtain ⟨rfl,rfl⟩ := Action.invoke.inj h
          exact Or.inl ⟨rfl,v,hv,List.mem_cons_self,by rw [he],
            [],(rc o v).1++(timedBatch rc d t xs).1,by rw [he]; simp [timedBatch,hv,hb]⟩
        · exact Or.inr ⟨(a,v),List.mem_cons_self,hv,h,[Action.invoke c a],(timedBatch rc c t xs).1,
            by simp [timedBatch,hv,hb]⟩
        · rcases ih hSorted h with ⟨rfl,s,hs,hS,hPass,w,z,hEq⟩ |
              ⟨p,hp,hpt,hm,u,w,hEq⟩
          · refine Or.inl ⟨rfl,s,hs,List.mem_cons_of_mem _ hS,?_,?_⟩
            · by_cases hvs : v < s <;> simp [timedBatch,hvs,hb,hPass]
            · by_cases hvs : v < s
              · exact ⟨w,z,by simp only [timedBatch,hv,hvs,hb,ite_true,Bool.false_eq_true,
                  ite_false,hEq,List.cons_append,List.append_assoc]⟩
              · have hh := timedBatch_nil_of_no_before rc d s xs fun q hq =>
                  (le_of_not_gt hvs).trans (hLow q hq)
                refine ⟨Action.invoke d a::((rc a v).1++w),z,?_⟩
                simp only [timedBatch,hv,hvs,hb,hh,hEq,ite_true,Bool.false_eq_true,ite_false,
                  List.nil_append,List.cons_append,List.append_assoc]
          · exact Or.inr ⟨p,List.mem_cons_of_mem _ hp,hpt,hm,
              Action.invoke c a::((rc a v).1++u),w,
              by simp only [timedBatch,hv,hb,ite_true,Bool.false_eq_true,ite_false,hEq,
                List.cons_append,List.append_assoc]⟩
      · simp only [timedBatch,hv,ite_true,hb,List.mem_cons] at h
        rcases h with h | h
        · obtain ⟨rfl,rfl⟩ := Action.invoke.inj h
          exact Or.inl ⟨rfl,v,hv,List.mem_cons_self,by rw [he],
            [],(rc o v).1,by rw [he]; simp [timedBatch,hv,hb]⟩
        · exact Or.inr ⟨(a,v),List.mem_cons_self,hv,h,[Action.invoke c a],[],
            by simp [timedBatch,hv,hb]⟩
    · have h' : Action.invoke d o ∈ (timedBatch rc c t xs).1 := by simpa [timedBatch,hv] using h
      rcases ih hSorted h' with ⟨rfl,s,hs,hS,hPass,w,z,hEq⟩ |
          ⟨p,hp,hpt,hm,u,w,hEq⟩
      · have hvs : ¬v < s := fun hz => hv (hz.trans hs)
        exact Or.inl ⟨rfl,s,hs,List.mem_cons_of_mem _ hS,by simp [timedBatch,hvs,hPass],
          w,z,by simp [timedBatch,hv,hvs,hEq]⟩
      · exact Or.inr ⟨p,List.mem_cons_of_mem _ hp,hpt,hm,u,w,by simpa [timedBatch,hv] using hEq⟩

theorem timed_reached_preceding_block
    (get : O → V) (catalog : C → List O) (next : O → C)
    (fuel : ℕ) (c : C) (t : V) {d : C} {o : O}
    (h : Action.invoke d o ∈ (timed get catalog next fuel c t).1) :
    ∃ j ≤ fuel, ∃ early gap late,
      (timed get catalog next j d (get o)).2 = true ∧
      (timed get catalog next fuel c t).1 =
        early ++ (timed get catalog next j d (get o)).1 ++ gap ++ Action.invoke d o :: late := by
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
    rcases timedBatch_capture_or_descendant rc c t ord (ordered_pairwise get _) hN with
          ⟨rfl,s,_,hS,hPass,w,z,hEq⟩ | ⟨p,hp,_,hm,u,w,he⟩
    · have hV : s = get o := by
        have hh := (List.mergeSort_perm (catalog d |>.map (fun o => (o,get o)))
          (fun a b => decide (a.2 ≤ b.2))).mem_iff.mp hS
        obtain ⟨o',_,hq⟩ := List.mem_map.mp hh
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj hq
        rfl
      subst s
      refine ⟨j+1,le_rfl,[],w,z,hPass,?_⟩
      change (catalog d).map (Action.read d)++(timedBatch rc d t ord).1 =
        [] ++ ((catalog d).map (Action.read d)++
          (timedBatch rc d (get o) ord).1) ++ w ++ Action.invoke d o :: z
      rw [hEq]
      simp [List.append_assoc]
    · obtain ⟨j',hj,u',gap,w',hPass,hh⟩ := ih (next p.1) p.2 hm
      refine ⟨j',hj.trans (Nat.le_succ j),(catalog c).map (Action.read c)++u++u',
        gap,w'++w,hPass,?_⟩
      change (catalog c).map (Action.read c)++(timedBatch rc c t ord).1 = _
      rw [he]
      dsimp [rc]
      rw [hh]
      simp [List.append_assoc]

theorem timedBook_reached_preceding_block
    (get : O → V) (catalog : C → List O) (next : O → C)
    (fuel : ℕ) (t : V) (cs : List C) {d : C} {o : O}
    (h : Action.invoke d o ∈ (timedBook get catalog next fuel t cs).1) :
    ∃ j ≤ fuel, ∃ early gap late,
      (timed get catalog next j d (get o)).2 = true ∧
      (timedBook get catalog next fuel t cs).1 =
        early ++ (timed get catalog next j d (get o)).1 ++ gap ++ Action.invoke d o :: late := by
  induction cs with
  | nil => simp [timedBook] at h
  | cons c cs ih =>
    cases hb : (timed get catalog next fuel c t).2
    · obtain ⟨j,hj,u,v,w,hPass,he⟩ := timed_reached_preceding_block get catalog next fuel c t
        (by simpa [timedBook,hb] using h)
      exact ⟨j,hj,u,v,w,hPass,by simpa [timedBook,hb] using he⟩
    · simp only [timedBook,hb,ite_true,List.mem_append] at h
      rcases h with h | h
      · obtain ⟨j,hj,u,v,w,hPass,he⟩ := timed_reached_preceding_block get catalog next fuel c t h
        exact ⟨j,hj,u,v,w++(timedBook get catalog next fuel t cs).1,hPass,
          by simp only [timedBook,hb,ite_true,he,List.append_assoc,List.cons_append]⟩
      · obtain ⟨j,hj,u,v,w,hPass,he⟩ := ih h
        exact ⟨j,hj,(timed get catalog next fuel c t).1++u,v,w,hPass,
          by simp only [timedBook,hb,ite_true,he,List.append_assoc]⟩

end JSP960.BookJointSurvival.Timeline
