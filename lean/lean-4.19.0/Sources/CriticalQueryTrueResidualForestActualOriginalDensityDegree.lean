module

public import CriticalQueryTrueResidualForestActualOriginalDensityClip
public import CriticalQueryTrueResidualForestActualOriginalOmissionRMS
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset SimpleGraph Predictable
open scoped Classical
noncomputable section
variable {V : Type*} 

theorem forest_holeDensity_meanDegree (G : SimpleGraph V) [DecidableRel G.Adj] (H : Finset V) :
    forestHoleDensity G H=forestActualMeanDegree H G/(H.card:ℝ) := by
  simp only [forestHoleDensity,forestActualMeanDegree,forestUniformMean,forestHostDegree,pow_two,div_div]

theorem forest_hole_meanDegree_card (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : Finset V) (hH : 0<(H.card:ℝ)) :
    (∑ x∈H,((H.filter (G.Adj x)).card:ℝ))=(H.card:ℝ)*forestActualMeanDegree H G := by
  unfold forestActualMeanDegree forestUniformMean forestHostDegree
  simp_rw [forest_adj_degree_card H G]
  field_simp [hH.ne']

theorem forest_original_density_gives_positive_mean
    (G : SimpleGraph V) [DecidableRel G.Adj] (H : Finset V) (p δ : ℝ)
    (hp : 0<p) (hH : 0<(H.card:ℝ)) (hδ : δ≤1/2)
    (hq : |forestHoleDensity G H-p|≤p*δ) :
    p*(H.card:ℝ)/2≤forestActualMeanDegree H G ∧ 0<forestActualMeanDegree H G := by
  rw [forest_holeDensity_meanDegree] at hq
  have hq' : p/2≤forestActualMeanDegree H G/(H.card:ℝ) := by
    have ht := (abs_le.mp hq).1
    linarith [mul_le_mul_of_nonneg_left hδ hp.le]
  have h := (le_div_iff₀ hH).mp hq'
  refine ⟨?_,?_⟩
  · linarith
  · exact (show 0<p/2*(H.card:ℝ) by positivity).trans_le h

end
end JSP960.CriticalQuery.FixedSample

