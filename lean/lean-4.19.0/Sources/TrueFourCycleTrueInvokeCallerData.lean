module

public import TrueFourCycleTimedChildSupport
public import TrueFourCyclePhysicalTraceFamily
@[expose] public section

/-! Any actual invoke inside a typed terminal scan comes either from
its singleton root or from a strict earlier call inside a genuine
paired child. Its omitted parent is necessarily at the current
threshold or later than the selected candidate. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookJointSurvival.InvocationProgram
noncomputable section

set_option maxHeartbeats 850000 in
theorem actual_invocation_caller_data
    {Root : Type*} {g : Graph} {os : List Offer} {L : ℕ}
    (hinit : ∀ T∈os,Eligible g T) (p : OfferType os→ℝ)
    (k : ℕ) (c : Call Root g os L) (t : ℝ)
    (hOne : focusHasSingleContact c)
    (hTime : ∀ T : OfferType os,(physicalCall c).parent=some T.val → t≤p T)
    (d : Call Root g os L) (a : Address Root g os L)
    (h : Action.invoke d a∈(timed (p ∘ Prod.snd) catalog nextCall k c t).1) :
    a∈catalog d ∧ focusHasSingleContact d ∧
      (∀ T : OfferType os,(physicalCall d).parent=some T.val → p a.2<p T) := by
  let X := actualPresentation Root g os L hinit
  induction k generalizing c t with
  | zero => cases h
  | succ k ih =>
    let get : Address Root g os L→ℝ := p ∘ Prod.snd
    let rc := fun a v => timed get catalog nextCall k (nextCall a) v
    let menu := InvocationProgram.ordered get (catalog c)
    have hi : Action.invoke d a∈(timedBatch rc c t menu).1 := by
      change Action.invoke d a∈(catalog c).map (Action.read c)++(timedBatch rc c t menu).1 at h
      rcases List.mem_append.mp h with hz|hz
      · obtain ⟨q,_,he⟩ := List.mem_map.mp hz
        cases he
      · exact hz
    rcases timedBatch_recorded_invoke_is_direct_or_child rc c t menu d a hi with
      ⟨rfl,u,hu,ht,_⟩|⟨b,hb,_,hbd,_⟩
    · refine ⟨fst_mem_of_ordered hu,hOne,?_⟩
      have hu' := ordered_mem_value get _ (a,u) hu
      change u=p a.2 at hu'
      intro T hP
      exact (hu'.symm.trans_lt ht).trans_le (hTime T hP)
    · have hb' := fst_mem_of_ordered hb
      have hd := X.childFocus c b.1 hb'
      have hB : focusHasSingleContact (nextCall b.1) := by
        apply parent_inside_focus_has_single_contact (nextCall b.1) b.1.2.val rfl
        change (X.data (X.next b.1)).focus⊆_
        rw [hd]
        exact Finset.sdiff_subset
      have hU (T : OfferType os) (hT : (physicalCall (nextCall b.1)).parent=some T.val) : b.2≤p T := by
        have hE : b.1.2=T := Subtype.ext (Option.some.inj hT)
        have hV := ordered_mem_value get (catalog c) b hb
        change b.2=p b.1.2 at hV
        rw [hE] at hV
        exact hV.le
      exact ih (nextCall b.1) b.2 hB hU hbd

end
end JSP960.TrueFourCycle
