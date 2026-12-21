module

public import CriticalQueryTrueResidualCenter
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset
noncomputable section
variable {V : Type*} [Fintype V]

theorem residualRawTwoWalks_comm (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) :
    residualRawTwoWalks G x y=residualRawTwoWalks G y x := by
  unfold residualRawTwoWalks
  have h : hostHits G x (neighbors G y)=hostHits G y (neighbors G x) := by
    ext z
    simp only [neighbors,hostHits,mem_filter,mem_univ,true_and]
    tauto
  rw [h]

def residualThreeWalks (G : SimpleGraph V) [DecidableRel G.Adj] (x z : V) : ℝ :=
  ∑ u∈neighbors G z,residualRawTwoWalks G u x

/-- Four-walk Gram recounted by the last edge. The estimate may now
use bounds on true three-walks rather than a direct spectral statistic. -/
theorem residualRawTwoWalks_gram_last_edge (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) :
    residualColumnGram (residualRawTwoWalks G) x y=
      ∑ z∈neighbors G y,residualThreeWalks G x z := by
  classical
  have ha (u : V) : residualRawTwoWalks G u y=
      ∑ z∈neighbors G y,if G.Adj z u then (1:ℝ) else 0 := by
    unfold residualRawTwoWalks
    simp only [hostHits,←sum_filter,sum_const,one_mul,nsmul_eq_mul]
    simp_rw [G.adj_comm u,mul_one]
  have hb (z : V) : residualThreeWalks G x z=
      ∑ u,if G.Adj z u then residualRawTwoWalks G u x else 0 := by
    unfold residualThreeWalks neighbors hostHits
    rw [sum_filter]
  unfold residualColumnGram
  simp_rw [ha,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro z hz
  rw [hb]
  apply sum_congr rfl
  intro u _
  split <;> simp_all

/-- The exceptional one-edge backtracking correction only intersects
the last neighbor list in a two-neighbor intersection, never D sites. -/
theorem residual_four_walk_upper_from_three (G : SimpleGraph V) [DecidableRel G.Adj]
    (D ε X B : ℝ) (hD : 0≤D) (hε : 0≤ε) (hX : 0≤X)
    (hDeg : ∀ v,degreeReal G v≤(1+ε)*D)
    (hCodeg : ∀ x y,x≠y→ residualRawTwoWalks G x y≤B)
    (h3 : ∀ x z,residualThreeWalks G x z≤X+(if G.Adj x z then 2*(1+ε)*D else 0)) :
    ∀ x y,x≠y→ residualColumnGram (residualRawTwoWalks G) x y≤
      (1+ε)*D*X+B*(2*(1+ε)*D) := by
  classical
  intro x y hxy
  rw [residualRawTwoWalks_gram_last_edge]
  calc
    _ ≤ ∑ z∈neighbors G y,(X+(if G.Adj x z then 2*(1+ε)*D else 0)) :=
      sum_le_sum (fun z _=>h3 x z)
    _ = degreeReal G y*X+residualRawTwoWalks G x y*(2*(1+ε)*D) := by
      rw [sum_add_distrib,sum_const,nsmul_eq_mul,←sum_filter,sum_const,nsmul_eq_mul]
      rfl
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right (hDeg y) hX)
      (mul_le_mul_of_nonneg_right (hCodeg x y hxy) (by positivity))

end
end JSP960.CriticalQuery.FixedSample
