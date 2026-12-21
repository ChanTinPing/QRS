module

public import BookPrivateCavitySameMStaticObservedFibre
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open Reservoir
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem physical_observed_fibre_marked_budget (A : V → V → Bool)
    (sym : ∀ x y,A x y=A y x) (b : Sym2 V → Bool) (Base : RowState V) (p : Finset V)
    (d parity r : ℕ) (uv : Bool)
    (hData : StaticExteriorInput A sym b Base p d)
    (hParity : ∀ S T : RowState V,rowPairEligible d S T → actualCropParityBounds A sym b Base S T p)
    (hZ : pinActivityCap (Fintype.card V)≤1/4)
    (hdLo : Real.sqrt (Fintype.card V)/2≤d)
    (hdHi : (d:ℝ)≤(18/25:ℝ)*Real.sqrt (Fintype.card V))
    (hD : ∀ x,degreeReal A x≤d)
    (hRoom : r+1+d*d+3*d≤Fintype.card V) (hRoom' : (1/5:ℝ)*(d:ℝ)^2≤r)
    (s K : ℕ) (hN : 1≤Fintype.card V)
    (hBudget : 2*d≤exactOutsideFullBudget A sym b Base) :
    let F := fullExposedEdges A sym b
    let R := fullMaskedEdges b
    let M := exactOutsideFullBudget A sym b Base
    let U := cappedObservedCodes F R p uv M d parity
    (∑ z∈U,((frozenMarkedCover F s K uv d parity z.1).card:ℝ)) ≤
      (200*Real.exp 4)*forestMomentConst s*(Real.sqrt (Fintype.card V))^s*(U.card:ℝ) := by
  classical
  dsimp only
  let F := fullExposedEdges A sym b
  let R := fullMaskedEdges b
  let M := exactOutsideFullBudget A sym b Base
  let U := cappedObservedCodes F R p uv M d parity
  change (∑ z∈U,((frozenMarkedCover F s K uv d parity z.1).card:ℝ))≤_
  unfold U
  rw [cappedObservedCodes_row_sum F R p uv M d parity hBudget
    (fun X=>((frozenMarkedCover F s K uv d parity X).card:ℝ))]
  have hU : (U.card:ℝ)=∑ X∈cappedRowStates F uv d parity,rowWeight F R p uv M X := by
    have H := cappedObservedCodes_row_sum F R p uv M d parity hBudget (fun _=>1)
    simp only [Finset.sum_const,nsmul_eq_mul,mul_one] at H
    exact H
  rw [show (cappedObservedCodes F R p uv M d parity).card=U.card from rfl,hU]
  have h := actual_frozen_marked_cover_moment A sym b Base p d parity r uv hData hParity hZ
    hdLo hdHi hD hRoom hRoom' s K hN
  exact h.trans_eq (by ring)

end JSP960.BookPrivateCavity.SameM
