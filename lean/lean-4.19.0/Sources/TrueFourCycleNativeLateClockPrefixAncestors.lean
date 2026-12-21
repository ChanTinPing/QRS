module

public import TrueFourCycleNativeLateOldRosterClockOrder
public import TrueFourCycleNativePredictableCoordInjective
@[expose] public section

/-! With logical clock keys, use actual addressed ancestor events,
not a priority function factored through raw triangle type on the
unvisited continuation. Every ancestor below is in the literal
retained prefix of the same phase. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline InvocationProgram
open scoped List
noncomputable section

set_option maxHeartbeats 5300000 in
theorem timedBatch_prefix_invoke_direct_or_retained_child
    {C O V : Type*} [LinearOrder V]
    (run : O→V→List (Action C O)×Bool) (c : C) (t : V) (ls : List (O×V)) (n : ℕ)
    (d : C) (o : O)
    (h : Action.invoke d o∈(timedBatch run c t ls).1.take n) :
    (d=c ∧ ∃ v,(o,v)∈ls ∧ v<t) ∨
    ∃ p∈ls,∃ k : ℕ,p.2<t ∧ Action.invoke c p.1∈(timedBatch run c t ls).1.take n ∧
      Action.invoke d o∈(run p.1 p.2).1.take k ∧
      (run p.1 p.2).1.take k⊆(timedBatch run c t ls).1.take n := by
  induction ls generalizing n with
  | nil => simp [timedBatch] at h
  | cons a ls ih =>
    obtain ⟨a,w⟩ := a
    by_cases hw : w<t
    · cases n with
      | zero => simp at h
      | succ n =>
        cases hb : (run a w).2
        · have hx : (timedBatch run c t ((a,w)::ls)).1.take (n+1)=
              Action.invoke c a :: (((run a w).1.take n)++
                ((timedBatch run c t ls).1.take (n-(run a w).1.length))) := by
            simp [timedBatch,hw,hb,List.take_append_eq_append_take]
          rw [hx] at h ⊢
          rcases List.mem_cons.mp h with hD|hRest
          · obtain ⟨rfl,rfl⟩ := Action.invoke.inj hD
            exact Or.inl ⟨rfl,w,List.mem_cons_self,hw⟩
          · rcases List.mem_append.mp hRest with hC|hR
            · exact Or.inr ⟨(a,w),List.mem_cons_self,n,hw,List.mem_cons_self,hC,
                fun _ hy=>List.mem_cons_of_mem _ (List.mem_append_left _ hy)⟩
            · have hS : (timedBatch run c t ls).1.take (n-(run a w).1.length)⊆
                Action.invoke c a :: ((run a w).1.take n ++ (timedBatch run c t ls).1.take (n-(run a w).1.length)) :=
                fun _ hy=>List.mem_cons_of_mem _ (List.mem_append_right _ hy)
              rcases ih _ hR with ⟨hd,u,hu,hut⟩|⟨p,hp,k,hpt,hA,hI,hSub⟩
              · exact Or.inl ⟨hd,u,List.mem_cons_of_mem _ hu,hut⟩
              · exact Or.inr ⟨p,List.mem_cons_of_mem _ hp,k,hpt,hS hA,hI,hSub.trans hS⟩
        · have hx : (timedBatch run c t ((a,w)::ls)).1.take (n+1)=
              Action.invoke c a :: (run a w).1.take n := by simp [timedBatch,hw,hb]
          rw [hx] at h ⊢
          rcases List.mem_cons.mp h with hD|hC
          · obtain ⟨rfl,rfl⟩ := Action.invoke.inj hD
            exact Or.inl ⟨rfl,w,List.mem_cons_self,hw⟩
          · exact Or.inr ⟨(a,w),List.mem_cons_self,n,hw,List.mem_cons_self,hC,
              fun _ hy=>List.mem_cons_of_mem _ hy⟩
    · have hx : (timedBatch run c t ((a,w)::ls)).1.take n=
          (timedBatch run c t ls).1.take n := by simp [timedBatch,hw]
      rw [hx] at h ⊢
      rcases ih _ h with ⟨hd,u,hu,hut⟩|⟨p,hp,k,hpt,hA,hI,hSub⟩
      · exact Or.inl ⟨hd,u,List.mem_cons_of_mem _ hu,hut⟩
      · exact Or.inr ⟨p,List.mem_cons_of_mem _ hp,k,hpt,hA,hI,hSub⟩

variable {Root : Type*} {g : Graph} {os : List Offer} {B : ℕ}

set_option maxHeartbeats 6500000 in
theorem actual_invoked_prefix_ancestors_have_their_original_clocks
    (get : Address Root g os B→ℝ) (D : ℕ) (r : Call Root g os B) (t : ℝ)
    (hCap : D+r.history.back.length≤B) (n : ℕ)
    (c : Call Root g os B) (o : Address Root g os B)
    (hI : Action.invoke c o∈(timed get catalog nextCall D r t).1.take n) :
    ∃ anc : List (Address Root g os B),
      anc.map Prod.snd ++ r.history.back=c.history.back ∧ get o<t ∧
      ∀ a∈anc,get o<get a ∧
        ∃ d,Action.invoke d a∈(timed get catalog nextCall D r t).1.take n := by
  induction D generalizing r t n with
  | zero => simp [timed] at hI
  | succ D ih =>
    let front := (catalog r).map (Action.read r)
    let ls := ordered get (catalog r)
    let body := fun a u=>timed get catalog nextCall D (nextCall a) u
    let k := n-front.length
    let tail := (timedBatch body r t ls).1.take k
    have hShape : (timed get catalog nextCall (D+1) r t).1.take n=front.take n++tail := by
      change (front++(timedBatch body r t ls).1).take n=_
      exact List.take_append_eq_append_take
    have hTail : Action.invoke c o∈tail := by
      rw [hShape] at hI
      rcases List.mem_append.mp hI with hR|hC
      · obtain ⟨a,_,hA⟩ := List.mem_map.mp ((List.take_sublist n front).subset hR)
        cases hA
      · exact hC
    rcases timedBatch_prefix_invoke_direct_or_retained_child body r t ls k c o hTail with
      ⟨hc,u,hu,hLt⟩|⟨p,hp,N,hLt,hAt,hChild,hSub⟩
    · subst c
      have hE := ordered_mem_value get (catalog r) (o,u) hu
      exact ⟨[],rfl,hE ▸ hLt,by simp⟩
    · have hE := ordered_mem_value get (catalog r) p hp
      have hF : p.1.1=r := (catalog_mem.mp (fst_mem_of_ordered hp)).1
      have hL : p.1.1.history.back.length<B := by rw [hF]; omega
      have hHist : (nextCall p.1).history.back=p.1.2::r.history.back := by
        rw [show (nextCall p.1).history.back=(p.1.1.history.push p.1.2).back from rfl,
          History.push_back_of_lt _ _ hL,hF]
      have hLim : D+(nextCall p.1).history.back.length≤B := by rw [hHist,List.length_cons]; omega
      obtain ⟨anc,hAnc,hBefore,hPay⟩ := ih (nextCall p.1) p.2 hLim N hChild
      refine ⟨anc++[p.1],?_,hBefore.trans hLt,?_⟩
      · simpa only [List.map_append,List.map_cons,List.map_nil,List.append_assoc,List.cons_append,
          List.nil_append,hHist] using hAnc
      · intro a ha
        obtain ha|ha := List.mem_append.mp ha
        · obtain ⟨hord,d,hd⟩ := hPay a ha
          exact ⟨hord,d,hShape.symm ▸ List.mem_append_right _ (hSub hd)⟩
        · obtain rfl := List.mem_singleton.mp ha
          exact ⟨hE ▸ hBefore,r,hShape.symm ▸ List.mem_append_right _ hAt⟩

end
end JSP960.TrueFourCycle

