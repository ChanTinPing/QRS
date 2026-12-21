module

public import CriticalQueryTrueResidualActualNativeGram
public import CriticalQueryTrueResidualForestActualHoleRMSTransfer
public import CriticalQueryTrueResidualForestSpectralProbability
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset SimpleGraph CriticalQuery.Predictable
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def residualTrueHoleRelativeVariance (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : Finset V) : ℝ :=
  let U := residualClosedHole G univ P
  let d := forestActualMeanDegree U G
  (∑ x∈U,(((hostHits G x U).card:ℝ)-d)^2)/((U.card:ℝ)*d^2)

theorem true_residual_degree_relative_variance_local_center
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finset V) (D A Off : ℝ)
    (Δ B : ℕ) (hΔ : ∀ x,(neighbors G x).card≤Δ)
    (hCodeg : ∀ x y,x≠y → (hostHits G x (neighbors G y)).card≤B)
    (hOff0 : 0≤Off) (hDiag : ∀ x,residualColumnGram (residualMeanCenteredCodegree G) x x≤A)
    (hOff : ∀ x y,x≠y→ residualColumnGram (residualMeanCenteredCodegree G) x y≤Off)
    (hU : (0:ℝ)<((residualClosedHole G univ P).card:ℝ)) :
    let U := residualClosedHole G univ P
    let d := forestActualMeanDegree U G
    residualTrueHoleRelativeVariance G P ≤
      3*((∑ x,(degreeReal G x-D)^2)+
        ((P.card:ℝ)*A+(P.card:ℝ)^2*Off)+
        2*(Δ:ℝ)*(P.card.choose 2*B:ℕ)+(B:ℝ)*(P.card.choose 2*B:ℕ)^2)/
        ((U.card:ℝ)*d^2) := by
  dsimp only
  let U := residualClosedHole G univ P
  let d := forestActualMeanDegree U G
  let c := D-(∑ y∈P,residualRawColumnMean G y)
  let f (x : V) := ((hostHits G x U).card:ℝ)
  have hf (x : V) : f x=forestHostDegree U (forestAdjMatrix G) x := by
    unfold f hostHits forestHostDegree forestAdjMatrix
    rw [Finset.card_filter]
    push_cast
    apply sum_congr rfl
    intro y _
    by_cases h : G.Adj x y <;> simp [h]
  have hM : ∑ x∈U,f x=(U.card:ℝ)*d := by
    simp_rw [hf]
    exact forest_actual_mean_degree_eq U G hU
  have h1 := degree_sum_centered_minimal U f d c hM
  have h2 := true_residual_degree_variance_local_center G P D A Off Δ B hΔ hCodeg hOff0 hDiag hOff
  unfold residualTrueHoleRelativeVariance
  exact div_le_div_of_nonneg_right (h1.trans h2) (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))

theorem true_residual_degree_relative_variance_half_sizes
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finset V) (D A Off : ℝ)
    (Δ B : ℕ) (hΔ : ∀ x,(neighbors G x).card≤Δ)
    (hCodeg : ∀ x y,x≠y → (hostHits G x (neighbors G y)).card≤B)
    (hOff0 : 0≤Off) (hA0 : 0≤A)
    (hDiag : ∀ x,residualColumnGram (residualMeanCenteredCodegree G) x x≤A)
    (hOff : ∀ x y,x≠y→ residualColumnGram (residualMeanCenteredCodegree G) x y≤Off)
    (hn : (0:ℝ)<(Fintype.card V:ℝ)) (hD : 0<D)
    (hU : (Fintype.card V:ℝ)/2≤((residualClosedHole G univ P).card:ℝ))
    (hd : D/2≤forestActualMeanDegree (residualClosedHole G univ P) G) :
    residualTrueHoleRelativeVariance G P ≤
      24*((∑ x,(degreeReal G x-D)^2)+
        ((P.card:ℝ)*A+(P.card:ℝ)^2*Off)+
        2*(Δ:ℝ)*(P.card.choose 2*B:ℕ)+(B:ℝ)*(P.card.choose 2*B:ℕ)^2)/
        ((Fintype.card V:ℝ)*D^2) := by
  let U := residualClosedHole G univ P
  let d := forestActualMeanDegree U G
  have hU0 : 0<(U.card:ℝ) := (half_pos hn).trans_le hU
  have hden : ((Fintype.card V:ℝ)*D^2)/8≤(U.card:ℝ)*d^2 := by
    have h := mul_le_mul hU (pow_le_pow_left₀ (half_pos hD).le hd 2)
      (sq_nonneg _) (Nat.cast_nonneg _)
    nlinarith only [h]
  have h := true_residual_degree_relative_variance_local_center G P D A Off Δ B hΔ hCodeg
    hOff0 hDiag hOff hU0
  apply h.trans
  let F : ℝ := (∑ x,(degreeReal G x-D)^2)+
        ((P.card:ℝ)*A+(P.card:ℝ)^2*Off)+
        2*(Δ:ℝ)*(P.card.choose 2*B:ℕ)+(B:ℝ)*(P.card.choose 2*B:ℕ)^2
  have hF : 0≤F := by
    unfold F
    positivity
  change 3*F/((U.card:ℝ)*d^2)≤24*F/((Fintype.card V:ℝ)*D^2)
  calc
    _ ≤ 3*F/(((Fintype.card V:ℝ)*D^2)/8) := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    _ = _ := by ring

#print axioms true_residual_degree_relative_variance_half_sizes
end
end JSP960.CriticalQuery.FixedSample

