module

public import TrueFourCycleNativeScopedAnnotated
public import TrueFourCycleTimedChildSupport
@[expose] public section

/-! No truncated history word is used by a real invoked caller.
The capacity is physical address length, not the subcritical
candidate row bound. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline InvocationProgram
noncomputable section
variable {Root : Type*} {g : Graph} {os : List Offer} {B : ℕ}
variable {V : Type*} [LinearOrder V]

theorem actual_timed_invoked_caller_within_history_capacity
    (get : Address Root g os B→V)
    (k : ℕ) (r : Call Root g os B) (t : V)
    (hC : k+r.history.back.length≤B)
    {c : Call Root g os B} {o : Address Root g os B}
    (hInv : Action.invoke c o∈(timed get catalog nextCall k r t).1) :
    c.history.back.length<B := by
  induction k generalizing r t with
  | zero => simp [timed] at hInv
  | succ m ih =>
    let rb := fun f v=>timed get catalog nextCall m (nextCall f) v
    let ord := ordered get (catalog r)
    have hBatch : Action.invoke c o∈(timedBatch rb r t ord).1 := by
      change Action.invoke c o∈(catalog r).map (Action.read r)++(timedBatch rb r t ord).1 at hInv
      rcases List.mem_append.mp hInv with h|h
      · obtain ⟨_,_,he⟩ := List.mem_map.mp h
        cases he
      · exact h
    rcases timedBatch_recorded_invoke_is_direct_or_child rb r t ord c o hBatch with
      ⟨he,_,_,_,_⟩|⟨f,hf,_,hBody,_⟩
    · rw [he]
      omega
    · have hR : f.1.1=r := (catalog_mem.mp (fst_mem_of_ordered hf)).1
      have hNext : (nextCall f.1).history.back.length≤r.history.back.length+1 := by
        change ((f.1.2::f.1.1.history.back).take B).length≤_
        rw [hR,List.length_take,List.length_cons]
        exact Nat.min_le_right _ _
      have hNew : m+(nextCall f.1).history.back.length≤B := by omega
      exact ih (nextCall f.1) f.2 hNew hBody

end
end JSP960.TrueFourCycle

