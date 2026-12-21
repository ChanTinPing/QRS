module

public import TrueFourCycleIndependentOffFreshTapeArmRead
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Matrix JSP960.TrueFourCycle JSP960.BookPrivateCavity
open JSP960.RemovalProcess JSP960.TerminalInvariants
open scoped Classical BigOperators Matrix
noncomputable section

private theorem off_fresh_list_map_injective {I J : Type*} (f : I→J) (hf : Function.Injective f) :
    Function.Injective (List.map f) := by
  intro L
  induction L with
  | nil => intro R h; cases R <;> simp_all
  | cons x L ih =>
    intro R h
    cases R with
    | nil => simp at h
    | cons y R =>
      simp only [List.map_cons,List.cons.injEq] at h
      exact congrArg₂ List.cons (hf h.1) (ih h.2)

theorem off_fresh_tape_closed_full_last {I : Type*} (A : I→I→Prop) (m : ℕ)
    (x y : I) (w : OffFreshWalkCode I m) (h : offFreshWalkClosedOK A m x w y) :
    (x::offFreshTapeReached m w).getLast?=some y := by
  have hEnd := (off_fresh_tape_closed_endpoints A m x y w h).2
  rw [off_fresh_tape_last_of_reached] at hEnd
  cases m with
  | zero => simpa [offFreshTapeReached] using congrArg some hEnd
  | succ m =>
    cases W : offFreshTapeReached (m+1) w with
    | nil =>
      have hl := off_fresh_tape_reached_length (m+1) w
      simp [W] at hl
    | cons z Z =>
      rw [W] at hEnd
      cases Z with
      | nil => simpa [List.getLast?] using congrArg some hEnd
      | cons v Z =>
        have hNonempty : (z::v::Z : List I).getLast?≠none := by simp
        cases hOpt : (z::v::Z : List I).getLast? with
        | none => exact (hNonempty hOpt).elim
        | some r =>
          have hr : r=y := by simpa [hOpt] using hEnd
          rw [List.getLast?_cons_cons,hOpt,hr]

set_option maxHeartbeats 850000 in
/-- Encoding all true simple endpoint tapes into their pair of
outward physical label lists preserves cardinality at every split. -/
theorem off_fresh_physical_ordered_arm_roster_card (G : Graph) (u : GraphVertex G)
    (hSort : ∀ e∈G.toFinset,e.1<e.2)
    (m l : ℕ) (hl : l ≤ m) (x y : effectivePhysicalSpoke G u)
    (F : Finset (effectivePhysicalSpoke G u)) :
    let A := offFreshSpokePhysicalLink G u
    let R := offFreshSimpleEndpointRoster A m x y F
    let read (w : OffFreshWalkCode (effectivePhysicalSpoke G u) m) :=
      let p := offFreshTapeOrderedArms x l (offFreshTapeReached m w)
      (p.1.map (fun e=>offEndpoint u.1 e.1.1),p.2.map (fun e=>offEndpoint u.1 e.1.1))
    (R.image read).card=R.card := by
  intro A R read
  apply Finset.card_image_of_injOn
  intro v hv w hw hEq
  have hPhys : Function.Injective (fun e : effectivePhysicalSpoke G u=>offEndpoint u.1 e.1.1) := by
    intro e f he
    apply (offFreshSpokeNeighborEquiv G u hSort).injective
    exact Subtype.ext he
  have hLeft := off_fresh_list_map_injective _ hPhys (congrArg Prod.fst hEq)
  have hRight := off_fresh_list_map_injective _ hPhys (congrArg Prod.snd hEq)
  have hArmEq : offFreshTapeOrderedArms x l (offFreshTapeReached m v) =
      offFreshTapeOrderedArms x l (offFreshTapeReached m w) := Prod.ext hLeft hRight
  have hClosed (p : OffFreshWalkCode (effectivePhysicalSpoke G u) m) (hp : p∈R) :
      offFreshWalkClosedOK A m x p y := by
    simp only [R,offFreshSimpleEndpointRoster,offFreshWalkClosedRoster,Finset.mem_filter] at hp
    exact hp.1.2
  apply off_fresh_tape_reached_injective m
  exact off_fresh_tape_arms_fixed_end_injective x y l _ _
    (off_fresh_tape_closed_full_last A m x y v (hClosed v hv))
    (off_fresh_tape_closed_full_last A m x y w (hClosed w hw))
    (by rw [List.length_cons,off_fresh_tape_reached_length]; omega)
    (by rw [List.length_cons,off_fresh_tape_reached_length]; omega)
    hArmEq

#print axioms off_fresh_physical_ordered_arm_roster_card
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
