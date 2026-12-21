module

public import BookPrivateCavitySameMStaticTrueDegreeGateRepeatCard
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset
open scoped Classical BigOperators
noncomputable section

inductive DegreeGateCompletionSlot
  | fresh | repeated | fixed
  deriving DecidableEq

def degreeGateSlotBudget (h L : ℕ) : DegreeGateCompletionSlot→ℕ
  | .fresh=>h
  | .repeated=>L
  | .fixed=>1

def degreeGateCompletionWords {X : Type*} [DecidableEq X]
    (next : List X→DegreeGateCompletionSlot→Finset X) :
    List DegreeGateCompletionSlot→List X→Finset (List X)
  | [],u=>{u}
  | k::K,u=>(next u k).biUnion (fun x=>degreeGateCompletionWords next K (u++[x]))

theorem degree_gate_completion_budget {X : Type*} [DecidableEq X]
    (next : List X→DegreeGateCompletionSlot→Finset X)
    (h L : ℕ) (hNext : ∀ u k,(next u k).card≤degreeGateSlotBudget h L k)
    (K : List DegreeGateCompletionSlot) (u : List X) :
    (degreeGateCompletionWords next K u).card≤h^(K.count .fresh)*L^(K.count .repeated) := by
  induction K generalizing u with
  | nil => simp [degreeGateCompletionWords]
  | cons k K ih =>
    have hcard : (degreeGateCompletionWords next (k::K) u).card≤
        (next u k).card*(h^(K.count .fresh)*L^(K.count .repeated)) := by
      calc
        _ ≤ ∑ x∈next u k,(degreeGateCompletionWords next K (u++[x])).card := card_biUnion_le
        _ ≤ ∑ _x∈next u k,h^(K.count .fresh)*L^(K.count .repeated) := sum_le_sum (fun x _=>ih _)
        _ = _ := by simp
    apply hcard.trans
    cases k <;> simp [List.count_cons,degreeGateSlotBudget,pow_succ]
    · calc
        _ ≤ h*(h^(K.count .fresh)*L^(K.count .repeated)) := Nat.mul_le_mul_right _ (hNext u .fresh)
        _ = _ := by ring
    · calc
        _ ≤ L*(h^(K.count .fresh)*L^(K.count .repeated)) := Nat.mul_le_mul_right _ (hNext u .repeated)
        _ = _ := by ring
    · simpa [degreeGateSlotBudget] using Nat.mul_le_mul_right (h^K.count .fresh*L^K.count .repeated) (hNext u .fixed)

theorem degree_gate_one_repeat_slot_saves_paid_type {X : Type*} [DecidableEq X]
    (next : List X→DegreeGateCompletionSlot→Finset X) (h L : ℕ)
    (hNext : ∀ u k,(next u k).card≤degreeGateSlotBudget h L k)
    (K : List DegreeGateCompletionSlot) (u : List X)
    (hR : K.count .repeated=1) :
    (degreeGateCompletionWords next K u).card*h≤(h^(K.count .fresh+1))*L := by
  have hBound := Nat.mul_le_mul_right h (degree_gate_completion_budget next h L hNext K u)
  rw [hR,pow_one] at hBound
  exact hBound.trans_eq (by rw [pow_succ]; ring)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
