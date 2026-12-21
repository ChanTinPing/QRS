module

public import CriticalQueryTrueResidualForestActualHoleAnchorTail
public import CriticalQueryTrueResidualForestActualHoleNeighborRMS
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset SimpleGraph Predictable
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V]

theorem forest_original_omission_degree_rms (G : SimpleGraph V) [DecidableRel G.Adj]
    (R S : Finset V) (D K : ℕ) (M c e k U : ℝ)
    (hCap : ∀ x∈R,(R.filter (G.Adj x)).card≤D)
    (hU : ∑ x∈R,(((R.filter (G.Adj x)).card:ℝ)-M)^2≤U)
    (hRows : ¬∃ J⊆S,J.card≤K ∧
      ∃ v∈residualClosedHole G R (S\J),
        e+k*(∑ y∈R.filter (G.Adj v),|((R.filter (G.Adj y)).card:ℝ)-M|) ≤
          |((forestHoleRow G R (S\J) v).card:ℝ)-c*((R.filter (G.Adj v)).card:ℝ)|)
    (J : Finset V) (hJS : J⊆S) (hJK : J.card≤K)
    (H : Finset V) (hH : H=residualClosedHole G R (S\J)) (A : ℝ)
    (hA : 0<A) (hN : 0<(H.card:ℝ))
    (hm : ∑ x∈H,((H.filter (G.Adj x)).card:ℝ)=(H.card:ℝ)*A) :
    (∑ x∈H,1/(H.card:ℝ)*(((H.filter (G.Adj x)).card:ℝ)/A-1)^2)≤
      (2*c^2*U+4*(H.card:ℝ)*e^2+4*k^2*(D:ℝ)^2*U)/((H.card:ℝ)*A^2) := by
  have hHR : H⊆R := by rw [hH,residualClosedHole]; exact sdiff_subset
  apply forest_hole_degree_rms_neighbor_transfer H R G hHR D hCap _ _ A M c e k U hA hN hm hU
  intro x hx
  rw [hH] at hx ⊢
  change |((forestHoleRow G R (S\J) x).card:ℝ)-c*((R.filter (G.Adj x)).card:ℝ)|≤_
  exact (lt_of_not_ge (fun hh=>hRows ⟨J,hJS,hJK,x,hx,hh⟩)).le
end
end JSP960.CriticalQuery.FixedSample

