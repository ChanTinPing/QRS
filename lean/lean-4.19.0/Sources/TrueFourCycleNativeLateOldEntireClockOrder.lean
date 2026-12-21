module

public import TrueFourCycleNativeLateActualOldRoster
public import TrueFourCycleNativeActualConeClockOrder
@[expose] public section

/-! Entire old clock chains, not just the immediate parent inequality.
The common clock in a phase is indexed by physical offer type;
proper ancestor clocks retain their real decreasing order through
any number of visits to other branches. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline InvocationProgram
open scoped List
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {B : ℕ}

set_option maxHeartbeats 1700000 in
theorem actual_clock_entire_history_decreases_in_original_phase
    (prio : OfferType os→ℝ) (D : ℕ) (r : Call Root g os B) (t : ℝ)
    (hCap : D+r.history.back.length≤B)
    (hRoot : r.history.back.Pairwise (fun a b=>prio a<prio b))
    (hHorizon : ∀ T∈r.history.back,t≤prio T)
    {c : Call Root g os B} {o : Address Root g os B}
    (hI : Action.invoke c o∈(timed (prio∘Prod.snd) catalog nextCall D r t).1) :
    (o.2::c.history.back).Pairwise (fun a b=>prio a<prio b) := by
  induction D generalizing r t with
  | zero => simp [timed] at hI
  | succ D ih =>
    let get (a : Address Root g os B) := prio a.2
    let ls := ordered get (catalog r)
    let rc := fun a u=>timed get catalog nextCall D (nextCall a) u
    have hM : Action.invoke c o∈(timedBatch rc r t ls).1 := by
      change Action.invoke c o∈(catalog r).map (Action.read r)++(timedBatch rc r t ls).1 at hI
      rcases List.mem_append.mp hI with h|h
      · obtain ⟨a,_,ha⟩ := List.mem_map.mp h
        cases ha
      · exact h
    rcases timedBatch_recorded_invoke_is_direct_or_child rc r t ls c o hM with
      ⟨hC,u,hU,hLt,_⟩|⟨p,hP,hLt,hC,_⟩
    · subst c
      have he : u=prio o.2 := ordered_mem_value get (catalog r) (o,u) hU
      exact List.Pairwise.cons (fun a ha=>(he ▸ hLt).trans_le (hHorizon a ha)) hRoot
    · have he : p.2=prio p.1.2 := ordered_mem_value get (catalog r) p hP
      have hOwn : p.1.1=r := (catalog_mem.mp (fst_mem_of_ordered hP)).1
      have hLen : p.1.1.history.back.length<B := by rw [hOwn]; omega
      have hW : (nextCall p.1).history.back=p.1.2::r.history.back := by
        rw [show (nextCall p.1).history.back=(p.1.1.history.push p.1.2).back from rfl,
          History.push_back_of_lt _ _ hLen,hOwn]
      apply ih (nextCall p.1) p.2 _ _ _ hC
      · rw [hW,List.length_cons]
        omega
      · rw [hW]
        exact List.Pairwise.cons (fun a ha=>(he ▸ hLt).trans_le (hHorizon a ha)) hRoot
      · intro a ha
        rw [hW] at ha
        rcases List.mem_cons.mp ha with rfl|ha
        · exact he.le
        · exact hLt.le.trans (hHorizon a ha)

theorem ordinary_private_tail_raw_sublist (ban : Finset Offer) (h : List (OfferType os)) :
    ((ordinaryPrivateTail ban h).map (thinType ban))<+h := by
  induction h with
  | nil => exact .slnil
  | cons x xs ih =>
    by_cases hx : x.val∈ban
    · simp only [ordinaryPrivateTail,hx,dif_pos,List.map_nil]
      exact List.nil_sublist _
    · have he : thinType ban (trimmedPresentType ban x hx)=x := Subtype.ext rfl
      simp only [ordinaryPrivateTail,hx,dif_neg,List.map_cons,he]
      exact ih.cons₂ x

theorem actual_invoked_old_clock_below_all_private_history_clocks
    (ban : Finset Offer) (prio : OfferType os→ℝ)
    (D : ℕ) (r : Call Root g os B) (t : ℝ) (hCap : D≤B) (hEmpty : r.history.back=[])
    (o : Address Root g os B)
    (hI : Action.invoke o.1 o∈(timed (prio∘Prod.snd) catalog nextCall D r t).1) :
    ∀ u∈privateCallWord ban o.1,prio o.2<prio (thinType ban u) := by
  have h := actual_clock_entire_history_decreases_in_original_phase prio D r t
    (by simpa only [hEmpty,List.length_nil,Nat.add_zero] using hCap)
    (by simp [hEmpty]) (by simp [hEmpty]) hI
  intro u hu
  apply (List.pairwise_cons.mp h).1
  apply (ordinary_private_tail_raw_sublist ban o.1.history.back).subset
  exact List.mem_map.mpr ⟨u,List.mem_reverse.mp hu,rfl⟩

end
end JSP960.TrueFourCycle
