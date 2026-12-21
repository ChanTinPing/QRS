module

public import BookPrivateCavitySameMStaticObservedPhysical
public import BookPrivateCavitySameMStaticObservedMoment
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open Reservoir
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def physicalObservationGraphs (F : Finset (Sym2 V)) (b : Sym2 V→Bool) (p : Finset V)
    (uv : Bool) (M d parity : ℕ) : Finset (V⊕Bool→V⊕Bool→Bool) := by
  classical
  exact Finset.univ.filter (physicalCappedObservation F b p uv M d parity)

theorem physicalObservationGraphs_eq_image
    (F : Finset (Sym2 V)) (b : Sym2 V→Bool) (p : Finset V) (uv : Bool) (M d parity : ℕ)
    (hp : parity<2) (hFF : ∀ e∈F,b e=false) (hFD : ∀ e∈F,¬e.IsDiag) :
    physicalObservationGraphs F b p uv M d parity =
      (cappedObservedCodes F (fullMaskedEdges b) p uv M d parity).image
        (fun z=>pinnedTwoRowGraph z.2 z.1.1 z.1.2 uv) := by
  classical
  ext G
  simpa only [physicalObservationGraphs,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image]
    using cappedObservation_code_iff F b p uv M d parity hp hFF hFD G

theorem physicalObservationGraphs_sum (F : Finset (Sym2 V)) (b : Sym2 V→Bool) (p : Finset V)
    (uv : Bool) (M d parity : ℕ)
    (hp : parity<2) (hFF : ∀ e∈F,b e=false) (hFD : ∀ e∈F,¬e.IsDiag) (w : RowState V→ℝ) :
    (∑ G∈physicalObservationGraphs F b p uv M d parity,w (decodedRootRows G)) =
    ∑ z∈cappedObservedCodes F (fullMaskedEdges b) p uv M d parity,w z.1 := by
  classical
  rw [physicalObservationGraphs_eq_image F b p uv M d parity hp hFF hFD,Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro z hz
    have hS : ∀ e∈z.2,¬e.IsDiag := by
      have hZ := (Finset.mem_sigma.mp hz).2
      unfold exactObservedExterior at hZ
      have hSub := Finset.mem_powerset.mp (Finset.mem_filter.mp hZ).1
      intro e he
      rcases Finset.mem_union.mp (hSub he) with h|h
      · exact hFD e h
      · exact (Finset.mem_filter.mp h).2.1
    rw [(decoded_pinnedRows_recover z.2 z.1.1 z.1.2 uv hS).1]
  · intro a _ b _ h
    have hh : (a.1,a.2)=(b.1,b.2) := pinnedTwoRow_code_injective (V:=V) uv h
    exact Sigma.ext (congrArg Prod.fst hh) (heq_of_eq (congrArg Prod.snd hh))


theorem physical_graph_observation_marked_budget (A : V → V → Bool)
    (sym : ∀ x y,A x y=A y x) (b : Sym2 V → Bool) (Base : RowState V) (p : Finset V)
    (d parity r : ℕ) (uv : Bool) (hp : parity<2)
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
    let M := exactOutsideFullBudget A sym b Base
    let U := physicalObservationGraphs F b p uv M d parity
    (∑ G∈U,((frozenMarkedCover F s K uv d parity (decodedRootRows G)).card:ℝ)) ≤
      (200*Real.exp 4)*forestMomentConst s*(Real.sqrt (Fintype.card V))^s*(U.card:ℝ) := by
  classical
  dsimp only
  let F := fullExposedEdges A sym b
  let M := exactOutsideFullBudget A sym b Base
  have hFF : ∀ e∈F,b e=false := by
    intro e he
    exact (Finset.mem_filter.mp he).2.2
  have hFD : ∀ e∈F,¬e.IsDiag := by
    intro e
    refine Sym2.inductionOn e ?_
    intro x y he hDiag
    have hxy := Sym2.mk_isDiag_iff.mp hDiag
    subst y
    have hxx : A x x=true := (Finset.mem_filter.mp he).2.1
    exact hData.triangle x x x hxx hxx hxx
  change (∑ G∈physicalObservationGraphs F b p uv M d parity,
    ((frozenMarkedCover F s K uv d parity (decodedRootRows G)).card:ℝ))≤_
  rw [physicalObservationGraphs_sum F b p uv M d parity hp hFF hFD
    (fun X=>((frozenMarkedCover F s K uv d parity X).card:ℝ))]
  have hCard := physicalObservationGraphs_sum F b p uv M d parity hp hFF hFD (fun _=>1)
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one] at hCard
  rw [hCard]
  exact physical_observed_fibre_marked_budget A sym b Base p d parity r uv hData hParity
    hZ hdLo hdHi hD hRoom hRoom' s K hN hBudget

end JSP960.BookPrivateCavity.SameM
