module

public import CriticalQueryTrueResidualActualResidualRMSSolver
public import CriticalQueryTrueResidualSimplePaths
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V]

def residualRawColumnMean (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) : ℝ :=
  (∑ u,residualRawTwoWalks G u x)/(Fintype.card V:ℝ)

def residualMeanCenteredCodegree (G : SimpleGraph V) [DecidableRel G.Adj] (u x : V) : ℝ :=
  residualRawTwoWalks G u x-residualRawColumnMean G x

theorem residualRawTwoWalks_column_sum (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :
    (∑ u,residualRawTwoWalks G u x)=∑ v∈neighbors G x,degreeReal G v := by
  have he (u : V) :
      residualRawTwoWalks G u x=∑ v∈neighbors G x,if G.Adj u v then (1:ℝ) else 0 := by
    unfold residualRawTwoWalks hostHits
    simp only [←sum_filter,sum_const,nsmul_eq_mul,mul_one]
  simp_rw [he]
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  unfold degreeReal
  simp_rw [G.adj_comm _ v]
  rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rfl

theorem residual_mean_centered_gram_identity (G : SimpleGraph V) [DecidableRel G.Adj]
    (x y : V) (hN : (Fintype.card V:ℝ)≠0) :
    residualColumnGram (residualMeanCenteredCodegree G) x y=
      residualColumnGram (residualRawTwoWalks G) x y-
        residualRawColumnMean G x*(∑ u,residualRawTwoWalks G u y) := by
  unfold residualColumnGram residualMeanCenteredCodegree
  simp only [sub_mul,mul_sub,sum_sub_distrib,←sum_mul,←mul_sum,sum_const,nsmul_eq_mul,Finset.card_univ]
  unfold residualRawColumnMean
  field_simp [hN]
  simp

/-- The leading calibrated term cancels exactly, not up to the source
sup-degree relative error multiplied by r². -/
theorem residual_mean_centered_gram_off_from_anchored_paths (G : SimpleGraph V) [DecidableRel G.Adj]
    (hTF : NoTriangle G) (Δ B E : ℝ)
    (hΔ : ∀ x,degreeReal G x≤Δ) (hE : 0≤E)
    (hB : ∀ x y,x≠y → residualRawTwoWalks G x y≤B)
    (hPath : ∀ x y,residualSimpleThreePaths G x y≤residualRawColumnMean G x*degreeReal G y+E) :
    ∀ x y,x≠y → residualColumnGram (residualMeanCenteredCodegree G) x y≤Δ*E+2*Δ*B := by
  classical
  intro x y hxy
  have hN : (Fintype.card V:ℝ)≠0 := by
    have : Nonempty V := ⟨x⟩
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hΔ0 : 0≤Δ := (Nat.cast_nonneg _).trans (hΔ x)
  have h3 (z : V) : residualThreeWalks G x z≤
       residualRawColumnMean G x*degreeReal G z+E+(if G.Adj x z then 2*Δ else 0) := by
    refine (residualThreeWalks_simple_bound G hTF x z).trans (add_le_add (hPath x z) ?_)
    split
    · linarith only [hΔ x,hΔ z]
    · rfl
  rw [residual_mean_centered_gram_identity G x y hN,residualRawTwoWalks_gram_last_edge,
    residualRawTwoWalks_column_sum]
  have hSum := sum_le_sum (s:=neighbors G y) (fun z _=>h3 z)
  simp only [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul] at hSum
  have hAdd : (∑ z∈neighbors G y,if G.Adj x z then 2*Δ else 0)=residualRawTwoWalks G x y*(2*Δ) := by
    rw [←sum_filter,sum_const,nsmul_eq_mul]
    rfl
  rw [hAdd] at hSum
  have he := mul_le_mul_of_nonneg_right (hΔ y) hE
  have hf := mul_le_mul_of_nonneg_right (hB x y hxy) (by positivity : 0≤2*Δ)
  change ((neighbors G y).card:ℝ)*E≤Δ*E at he
  linarith only [hSum,he,hf]

end
end JSP960.CriticalQuery.FixedSample

