module

public import CriticalQuerySignedMeanIdentity
public import CriticalQueryPopulationExposureCap
@[expose] public section

/-!
# True offspring error split into exactly five measurable terms
These are the degree deviation, signed processed-codegree deviation,
genuine overcount, forced-root correction, and the remaining finite-
population normalization difference. Any one can be bounded conditionally
without altering the original hypergeometric rate.
-/
namespace JSP960.CriticalQuery.FixedSample
open Finset FIFO Predictable
noncomputable section
variable {V : Type*} [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {P S : Finset V} {K : ℕ}
variable (C : TrueChronology G P S K)

def actualTotalCandidates (x0 : V) (i : ℕ) : ℕ :=
  (hostHits G (C.parent x0 i) (C.state i).unseen).card

def hostRowCount (x0 : V) (i : ℕ) : ℕ :=
  (hostHits G (C.parent x0 i) P).card

def trueExposed (i : ℕ) : ℕ := P.card-(C.state i).unseen.card

theorem true_exposed_identity (i : ℕ) (hi : i≤K) :
    ((P.card:ℝ)-(trueExposed C i:ℝ))=((C.state i).unseen.card:ℝ) := by
  have hU : (C.state i).unseen⊆P := by rw [C.population i hi]; exact sdiff_subset
  unfold trueExposed
  rw [Nat.cast_sub (card_le_card hU),sub_sub_cancel]

theorem actual_total_rate_decomposition (x0 : V) (i : ℕ) (hi : i∈C.popIndices)
    (D left : ℝ) (hn : 0<P.card) (hU : 0<(C.state i).unseen.card) :
    let N : ℝ := P.card
    let q : ℝ := left/((C.state i).unseen.card:ℝ)
    let T : ℝ := (C.state i).processed.card
    let E : ℝ := trueExposed C i
    q*(actualTotalCandidates C x0 i:ℝ)-left*D/N =
      q*((hostRowCount C x0 i:ℝ)-D) -
        q*((ordinaryRawCode C x0 i:ℝ)-(D^2/N)*T) + q*(C.oldCount x0 i:ℝ) -
        q*(newlyForcedLoss C x0 i:ℝ)+(left*D/N)*((E-D*T)/(N-E)) := by
  let N : ℝ := P.card
  let q : ℝ := left/((C.state i).unseen.card:ℝ)
  let T : ℝ := (C.state i).processed.card
  let E : ℝ := trueExposed C i
  have hiK := mem_range.mp (mem_filter.mp hi).1
  have hE : N-E=((C.state i).unseen.card:ℝ) := true_exposed_identity C i hiK.le
  have hN : N≠0 := by positivity
  have hDen : N-E≠0 := hE ▸ (show ((C.state i).unseen.card:ℝ)≠0 by positivity)
  have h := fixed_size_offspring_center_identity N D E T left
    (hostRowCount C x0 i) (ordinaryRawCode C x0 i) (C.oldCount x0 i) (newlyForcedLoss C x0 i) hN hDen
  dsimp only at h
  rw [hE] at h
  change q*(actualTotalCandidates C x0 i:ℝ)-left*D/N = _
  unfold actualTotalCandidates
  rw [ordinary_new_neighbors_exact C x0 i hi]
  have hE' : (P.card:ℝ)-(trueExposed C i:ℝ)=((C.state i).unseen.card:ℝ) := hE
  rw [hE']
  exact h

theorem actual_total_rate_square (x0 : V) (i : ℕ) (hi : i∈C.popIndices)
    (D left : ℝ) (hn : 0<P.card) (hU : 0<(C.state i).unseen.card) :
    let N : ℝ := P.card
    let q : ℝ := left/((C.state i).unseen.card:ℝ)
    let T : ℝ := (C.state i).processed.card
    let E : ℝ := trueExposed C i
    (q*(actualTotalCandidates C x0 i:ℝ)-left*D/N)^2 ≤
      5*((q*((hostRowCount C x0 i:ℝ)-D))^2 +
        (q*((ordinaryRawCode C x0 i:ℝ)-(D^2/N)*T))^2 + (q*(C.oldCount x0 i:ℝ))^2 +
        (q*(newlyForcedLoss C x0 i:ℝ))^2 + ((left*D/N)*((E-D*T)/(N-E)))^2) := by
  dsimp only
  rw [actual_total_rate_decomposition C x0 i hi D left hn hU]
  have h := inequality_five_square
    ((left/((C.state i).unseen.card:ℝ))*((hostRowCount C x0 i:ℝ)-D))
    (-((left/((C.state i).unseen.card:ℝ))*((ordinaryRawCode C x0 i:ℝ)-
      (D^2/(P.card:ℝ))*((C.state i).processed.card:ℝ))))
    ((left/((C.state i).unseen.card:ℝ))*(C.oldCount x0 i:ℝ))
    (-((left/((C.state i).unseen.card:ℝ))*(newlyForcedLoss C x0 i:ℝ)))
    ((left*D/(P.card:ℝ))*(((trueExposed C i:ℝ)-D*((C.state i).processed.card:ℝ))/
      ((P.card:ℝ)-(trueExposed C i:ℝ))))
  simpa only [sub_eq_add_neg,neg_sq] using h

#print axioms actual_total_rate_square
end
end JSP960.CriticalQuery.FixedSample
