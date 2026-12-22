module

public import TrueFourCycleNativeReachedChildReplace
@[expose] public section

/-! A timely named gate is genuinely entered once all earlier reached
candidates fail. The condition is on captured predecessors, not on
their hypothetical outcomes under a different outside tape. -/
namespace JSP960.TrueFourCycle
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open scoped List
noncomputable section
variable {O C V : Type*} [LinearOrder V]

theorem timedBatch_reaches_selected_if_reached_earlier_reject
    (A : O→V→List (Action C O)×Bool) (c : C) (t : V) (ls : List (O×V))
    (a : O) (u : V) (ha : (a,u)∈ls) (hu : u<t)
    (hStrict : ls.Pairwise (fun a b=>a.2<b.2))
    (hEarlier : ∀ z∈ls,z.2<u →
      (Action.invoke c z.1::(A z.1 z.2).1) <+ (timedBatch A c t ls).1 → (A z.1 z.2).2=false) :
    (Action.invoke c a::(A a u).1) <+ (timedBatch A c t ls).1 := by
  induction ls with
  | nil => simp at ha
  | cons z rest ih =>
    obtain ⟨o,v⟩ := z
    have captureHead (h : v<t) :
        (Action.invoke c o::(A o v).1)<+(timedBatch A c t ((o,v)::rest)).1 := by
      cases hA : (A o v).2
      · simp only [timedBatch,h,ite_true,hA,Bool.false_eq_true,ite_false]
        exact (List.prefix_append _ _).sublist.cons_cons _
      · simp [timedBatch,h,hA]
    rcases List.mem_cons.mp ha with hSame|hAfter
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj hSame
      exact captureHead hu
    · have hv : v<u := (List.pairwise_cons.mp hStrict).1 _ hAfter
      have ht : v<t := hv.trans hu
      have hb := hEarlier (o,v) List.mem_cons_self hv (captureHead ht)
      have hEmbed : (timedBatch A c t rest).1 <+ (timedBatch A c t ((o,v)::rest)).1 := by
        simp only [timedBatch,ht,ite_true,hb,Bool.false_eq_true,ite_false]
        exact (List.sublist_append_right _ _).cons _
      have hFin := ih hAfter (List.pairwise_cons.mp hStrict).2
        (fun z hz ht hCap => hEarlier z (List.mem_cons_of_mem _ hz) ht (hCap.trans hEmbed))
      exact hFin.trans hEmbed

end
end JSP960.TrueFourCycle

