module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostPlanMean
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped BigOperators Classical
noncomputable section

def degreeGatePaidMarkerCompletions {N s : ℕ} (R : Finset (Fin (s+2)→Fin N))
    (T : Finset Offer) (P : (Fin (s+2)→Fin N)→List ℕ→ℕ×ℕ)
    (V : (Fin (s+2)→Fin N)→ Finset ℕ) (Q : List DegreeGateCompletionSlot)
    (S : (Fin (s+2)→Fin N)→List ℕ)
    (mark : (Fin (s+2)→Fin N)→List ℕ→ Finset Offer) :
    Finset ((Fin (s+2)→Fin N) × List ℕ × Offer) :=
  R.biUnion fun f =>
    (degreeGateCompletionWords (degreeGateHostNext T (P f) (V f)) Q (S f)).biUnion fun W =>
      (mark f W).image fun t => (f,W,t)

theorem degree_gate_paid_marker_completions_card {N s : ℕ} (R : Finset (Fin (s+2)→Fin N))
    (T : Finset Offer) (P : (Fin (s+2)→Fin N)→List ℕ→ℕ×ℕ)
    (V : (Fin (s+2)→Fin N)→ Finset ℕ) (Q : List DegreeGateCompletionSlot)
    (S : (Fin (s+2)→Fin N)→List ℕ)
    (mark : (Fin (s+2)→Fin N)→List ℕ→ Finset Offer)
    (h L B : ℕ) (hRow : ∀ x y, (T.filter fun t=>canonicalEdge x y∈t.edges).card≤h)
    (hV : ∀ f∈R,(V f).card≤L) (hM : ∀ f∈R,∀ W,(mark f W).card≤B) :
    (degreeGatePaidMarkerCompletions R T P V Q S mark).card ≤
      R.card*(h^(Q.count .fresh)*L^(Q.count .repeated)*B) := by
  unfold degreeGatePaidMarkerCompletions
  apply card_biUnion_le.trans
  trans ∑ _f∈R,h^(Q.count .fresh)*L^(Q.count .repeated)*B
  · apply sum_le_sum
    intro f hf
    let C := degreeGateCompletionWords (degreeGateHostNext T (P f) (V f)) Q (S f)
    apply card_biUnion_le.trans
    calc
      _ ≤ ∑ _W∈C,B := sum_le_sum fun W _=>(card_image_le (s:=mark f W)).trans (hM f hf W)
      _ = C.card*B := by simp
      _ ≤ _ := by
        apply Nat.mul_le_mul_right
        refine (degree_gate_host_completion_card T (P f) (V f) h hRow (S f) Q).trans ?_
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hV f hf) _)
  · simp

theorem degree_gate_paid_marker_count_one_repeat {N s : ℕ} (R : Finset (Fin (s+2)→Fin N))
    (T : Finset Offer) (P : (Fin (s+2)→Fin N)→List ℕ→ℕ×ℕ)
    (V : (Fin (s+2)→Fin N)→ Finset ℕ) (Q : List DegreeGateCompletionSlot)
    (S : (Fin (s+2)→Fin N)→List ℕ)
    (mark : (Fin (s+2)→Fin N)→List ℕ→ Finset Offer)
    (h L : ℕ) (hRow : ∀ x y, (T.filter fun t=>canonicalEdge x y∈t.edges).card≤h)
    (hV : ∀ f∈R,(V f).card≤L) (hM : ∀ f∈R,∀ W,(mark f W).card≤h)
    (hQ : Q.count .repeated=1) :
    (degreeGatePaidMarkerCompletions R T P V Q S mark).card ≤
      R.card*(h^(Q.count .fresh+1)*L) := by
  have H := degree_gate_paid_marker_completions_card R T P V Q S mark h L h hRow hV hM
  rw [hQ,pow_one] at H
  exact H.trans_eq (by rw [pow_succ]; ring)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
