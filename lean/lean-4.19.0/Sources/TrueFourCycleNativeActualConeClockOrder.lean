module

public import TrueFourCycleNativeMixedConePositiveOld
public import TrueFourCycleTimedChildSupport
@[expose] public section

/-! Chronological ordering after a real repick. It is the parent
clock on the selected actual job that bounds the next gate clock.
A path position or catalogue order alone does not imply this. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookJointSurvival
open JSP960.BookJointSurvival.Timeline InvocationProgram
open scoped List
noncomputable section
variable {O C V : Type*} [LinearOrder V] {g : Graph} {os : List Offer} {L : ℕ}

theorem actual_timed_invocation_before_parent_mark
    (P : Presentation O C g os) (prio : Offer→V)
    (fuel : ℕ) (r : C) (t : V)
    (hRoot : ∀ T,(P.data r).parent=some T→t≤prio T)
    {c : C} {o : O}
    (hInv : Action.invoke c o∈(timed (prio∘P.kind) P.catalog P.next fuel r t).1) :
    prio (P.kind o)<t ∧ ∀ T,(P.data c).parent=some T→prio (P.kind o)<prio T := by
  induction fuel generalizing r t with
  | zero => simp [timed] at hInv
  | succ m ih =>
    let get := prio∘P.kind
    let ord := ordered get (P.catalog r)
    let run := fun a u=>timed get P.catalog P.next m (P.next a) u
    have hB : Action.invoke c o∈(timedBatch run r t ord).1 := by
      change Action.invoke c o∈(P.catalog r).map (Action.read r)++(timedBatch run r t ord).1 at hInv
      rcases List.mem_append.mp hInv with h|h
      · obtain ⟨_,_,h⟩ := List.mem_map.mp h
        cases h
      · exact h
    rcases timedBatch_recorded_invoke_is_direct_or_child run r t ord c o hB with
      ⟨hr,u,hU,hLt,_⟩ | ⟨q,hQ,hLt,hC,_⟩
    · subst c
      have h := ordered_mem_value get (P.catalog r) (o,u) hU
      change u=prio (P.kind o) at h
      have hBefore : prio (P.kind o)<t := h ▸ hLt
      exact ⟨hBefore,fun T hT=>hBefore.trans_le (hRoot T hT)⟩
    · have h := ordered_mem_value get (P.catalog r) q hQ
      change q.2=prio (P.kind q.1) at h
      have hParent := P.childParent r q.1 (fst_mem_of_ordered hQ)
      have hR (T : Offer) (hT : (P.data (P.next q.1)).parent=some T) : q.2≤prio T := by
        have he : P.kind q.1=T := Option.some.inj (hParent.symm.trans hT)
        exact (h.trans (congrArg prio he)).le
      obtain ⟨hBefore,hPar⟩ := ih (P.next q.1) q.2 hR hC
      exact ⟨hBefore.trans hLt,hPar⟩

theorem recordedConeRoute.strict_clock_word
    (P : Presentation O C g os) (prio : Offer→V) (τ : Fin L→Offer)
    (fuel : ℕ) (r₀ : C) (t : V)
    (hStart : ∀ T,(P.data r₀).parent=some T→t≤prio T)
    {xs : List (Action C O)} (hSub : xs⊆(timed (prio∘P.kind) P.catalog P.next fuel r₀ t).1)
    {seen : Finset ℕ} (hCh : Chronology P seen xs)
    {r c : C} {ls : List (Fin L×O)} (hR : recordedConeRoute P τ xs r ls c)
    (i : Fin L) (hPar : (P.data r).parent=some (τ i)) :
    (i::ls.map Prod.fst).IsChain (fun a b=>prio (τ b)<prio (τ a)) := by
  induction ls generalizing r i with
  | nil => simp
  | cons z ls ih =>
    obtain ⟨j,o⟩ := z
    obtain ⟨hi,ht,hR⟩ := hR
    have hClock := (actual_timed_invocation_before_parent_mark P prio fuel r₀ t hStart (hSub hi)).2 _ hPar
    have hP := (P.childParent r o (hCh.invoked_face_known P hi).1).trans (congrArg some ht)
    exact List.isChain_cons_cons.mpr ⟨ht ▸ hClock,ih hR j hP⟩

theorem repicked_clock_subword_strict
    (p : Fin L→V) {xs ys : List (Fin L)}
    (hX : xs.IsChain (fun a b=>p b<p a)) (hY : ys<+xs) :
    ys.Pairwise (fun a b=>p b<p a) := by
  let : IsTrans (Fin L) (fun a b=>p b<p a) := ⟨fun _ _ _ h₁ h₂=>h₂.trans h₁⟩
  exact List.isChain_iff_pairwise.mp (hX.sublist hY)

end
end JSP960.TrueFourCycle

