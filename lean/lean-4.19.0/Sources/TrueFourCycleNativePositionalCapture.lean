module

public import BookJointSurvivalCommonFuel
public import BookJointSurvivalReset
@[expose] public section

/-! Positional rather than membership-only capture. A selected
invocation in a stopped prefix carries its preceding cutoff assay
inside that same prefix, even if an equal-looking address could be
read again later in another job. -/
namespace JSP960.TrueFourCycle
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline InvocationProgram
open scoped List
variable {O C V : Type*} [LinearOrder V]

private theorem selected_in_append {X : Type*} (a : X)
    (u v pre post : List X) (h : u++v=pre++a::post) :
    (∃ tail,u=pre++a::tail) ∨
      ∃ ps,pre=u++ps ∧ v=ps++a::post := by
  rcases List.append_eq_append_iff.mp h with ⟨ps,hpre,hv⟩|⟨seg,hu,hs⟩
  · exact Or.inr ⟨ps,hpre,hv⟩
  · cases seg with
    | nil => exact Or.inr ⟨[],by simpa using hu.symm,by simpa using hs.symm⟩
    | cons b bs =>
      have hab := (List.cons.inj hs).1
      exact Or.inl ⟨bs,by simpa only [hab] using hu⟩

theorem actual_timed_batch_positional_capture
    (rc : O→V→List (Action C O)×Bool) (c : C) (t : V) (xs : List (O×V))
    (hSorted : xs.Pairwise (fun a b=>a.2≤b.2))
    {d : C} {o : O} {pre post : List (Action C O)}
    (hAt : (timedBatch rc c t xs).1=pre++Action.invoke d o::post) :
    (∃ s,d=c ∧ (o,s)∈xs ∧ s<t ∧ (timedBatch rc c s xs).2=true ∧
      (timedBatch rc c s xs).1<+:pre) ∨
    (∃ p∈xs, p.2<t ∧
      ∃ early childPre childPost, pre=early++childPre ∧
        (rc p.1 p.2).1=childPre++Action.invoke d o::childPost) := by
  induction xs generalizing pre post with
  | nil => simp [timedBatch] at hAt
  | cons p ps ih =>
    obtain ⟨a,v⟩ := p
    have hSort := (List.pairwise_cons.mp hSorted).2
    have hLow : ∀ z∈ps,v≤z.2 := (List.pairwise_cons.mp hSorted).1
    have hNil := timedBatch_nil_of_no_before rc c v ((a,v)::ps) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|hz
      · exact le_rfl
      · exact hLow z hz)
    by_cases hv : v<t
    · cases pre with
      | nil =>
        have hh : Action.invoke c a=Action.invoke d o := by
          cases hc : (rc a v).2 <;>
            simp [timedBatch,hv,hc] at hAt ⊢ <;> exact hAt.1
        obtain ⟨rfl,rfl⟩ := Action.invoke.inj hh
        exact Or.inl ⟨v,rfl,List.mem_cons_self,hv,by rw [hNil],by rw [hNil]⟩
      | cons b pre =>
        cases hc : (rc a v).2
        · simp only [timedBatch,hv,hc,Bool.false_eq_true,ite_true,ite_false,
            List.cons_append,List.cons.injEq] at hAt
          obtain ⟨rfl,hAt⟩ := hAt
          rcases selected_in_append (Action.invoke d o) (rc a v).1 (timedBatch rc c t ps).1 pre post hAt with
            ⟨childPost,hCh⟩ | ⟨psPre,rfl,hTail⟩
          · exact Or.inr ⟨(a,v),List.mem_cons_self,hv,[Action.invoke c a],pre,childPost,rfl,hCh⟩
          · rcases ih hSort hTail with ⟨s,dc,hO,hs,hsPass,hsPre⟩|⟨q,hq,hQ,early,childPre,childPost,hPre,hChild⟩
            · refine Or.inl ⟨s,dc,List.mem_cons_of_mem _ hO,hs,?_,?_⟩
              · by_cases hv' : v<s <;> simp [timedBatch,hv',hc,hsPass]
              · by_cases hv' : v<s
                · obtain ⟨u,hU⟩ := hsPre
                  refine ⟨u,?_⟩
                  simp only [timedBatch,hv',ite_true,hc,Bool.false_eq_true,ite_false,List.cons_append,List.append_assoc,hU]
                · have hnil := timedBatch_nil_of_no_before rc c s ps
                    (fun q hq=>(le_of_not_gt hv').trans (hLow q hq))
                  simp [timedBatch,hv',hnil]
            · exact Or.inr ⟨q,List.mem_cons_of_mem _ hq,hQ,
                Action.invoke c a::((rc a v).1++early),childPre,childPost,
                by simp only [hPre,List.cons_append,List.append_assoc],hChild⟩
        · simp only [timedBatch,hv,hc,ite_true,List.cons_append,List.cons.injEq] at hAt
          obtain ⟨rfl,hC⟩ := hAt
          exact Or.inr ⟨(a,v),List.mem_cons_self,hv,[Action.invoke c a],pre,post,rfl,hC⟩
    · have hTail : (timedBatch rc c t ps).1=pre++Action.invoke d o::post :=
        by simpa only [timedBatch,hv,ite_false] using hAt
      rcases ih hSort hTail with ⟨s,dc,hO,hs,hsPass,hsPre⟩|⟨q,hq,hQ,early,childPre,childPost,hPre,hChild⟩
      · have hv' : ¬v<s := fun h=>hv (h.trans hs)
        exact Or.inl ⟨s,dc,List.mem_cons_of_mem _ hO,hs,by simpa only [timedBatch,hv',ite_false] using hsPass,
          by simpa only [timedBatch,hv',ite_false] using hsPre⟩
      · exact Or.inr ⟨q,List.mem_cons_of_mem _ hq,hQ,early,childPre,childPost,hPre,hChild⟩


theorem actual_timed_positional_captured_prefix_local
    (get : O→V) (catalog : C→List O) (next : O→C)
    (k : ℕ) (r : C) (t : V) (hNo : ¬RawReach get catalog next k r t)
    {d : C} {o : O} {pre post : List (Action C O)}
    (hAt : (timed get catalog next k r t).1=pre++Action.invoke d o::post) :
    ∃ j≤k, (¬RawReach get catalog next j d (get o)) ∧
      (timed get catalog next j d (get o)).2=true ∧
      ∃ earlier, earlier++(timed get catalog next j d (get o)).1 <+: pre := by
  induction k generalizing r t pre post with
  | zero => simp [timed] at hAt
  | succ k ih =>
    let ord := ordered get (catalog r)
    let rc (a : O) (v : V) := timed get catalog next k (next a) v
    let eager := (catalog r).map (Action.read r)
    change eager++(timedBatch rc r t ord).1 = _ at hAt
    rcases selected_in_append (Action.invoke d o) eager (timedBatch rc r t ord).1 pre post hAt with
      ⟨tail,hE⟩|⟨batchPre,rfl,hBatch⟩
    · have hm := List.mem_append_right pre (show Action.invoke d o ∈ Action.invoke d o::tail from List.mem_cons_self)
      obtain ⟨a,_,ha⟩ := List.mem_map.mp (hE.symm ▸ hm)
      cases ha
    · rcases actual_timed_batch_positional_capture rc r t ord (ordered_pairwise get _) hBatch with
        ⟨s,rfl,ho,hs,hPass,hPre⟩|⟨q,hq,hLess,early,childPre,childPost,hPre,hChild⟩
      · have he := ordered_mem_value get (catalog d) (o,s) ho
        change s=get o at he
        subst s
        refine ⟨k+1,le_rfl,fun h=>hNo (rawReach_mono_cut get catalog next (k+1) d hs.le h),
          hPass,[],?_⟩
        obtain ⟨w,hw⟩ := hPre
        refine ⟨w,?_⟩
        change (eager++(timedBatch rc d (get o) ord).1)++w=eager++batchPre
        rw [List.append_assoc,hw]
      · have hQ := (List.mergeSort_perm _ _).mem_iff.mp hq
        obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hQ
        have hLocal : ¬RawReach get catalog next k (next a) (get a) :=
          fun h=>hNo ⟨a,ha,hLess,h⟩
        obtain ⟨j,hj,hRaw,hPass,b,hB⟩ := ih (next a) (get a) hLocal hChild
        refine ⟨j,hj.trans (Nat.le_succ _),hRaw,hPass,eager++early++b,?_⟩
        rw [hPre]
        obtain ⟨w,hw⟩ := hB
        refine ⟨w,?_⟩
        simpa only [List.append_assoc] using congrArg (fun z=>(eager++early)++z) hw

theorem actual_timed_positional_captured_prefix
    (get : O→V) (catalog : C→List O) (next : O→C)
    (k : ℕ) (r : C) (t : V) (hNo : ¬RawReach get catalog next k r t)
    {d : C} {o : O} {pre post : List (Action C O)}
    (hAt : (timed get catalog next k r t).1=pre++Action.invoke d o::post) :
    (timed get catalog next k d (get o)).2=true ∧
      (timed get catalog next k d (get o)).1⊆pre := by
  obtain ⟨j,hj,hRaw,hPass,b,hB⟩ := actual_timed_positional_captured_prefix_local get catalog next k r t hNo hAt
  have hEq := timed_agrees_above_raw_bound get catalog next j j k d (get o) le_rfl hj hRaw
  rw [hEq] at hPass hB
  exact ⟨hPass,fun a ha=>hB.subset (List.mem_append_right _ ha)⟩

end JSP960.TrueFourCycle

