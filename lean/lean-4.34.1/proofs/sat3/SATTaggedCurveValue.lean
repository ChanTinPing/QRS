module

public import SATTaggedSlope
public import SATTaggedPriceInput
@[expose] public section

/-! A signed price curve as a single real polynomial. The negative
coefficients can be discarded from the upper curvature bound only. -/
noncomputable section
namespace Response.SATSign.Tagged.Packing
open Set Finset

def signedAt (S : Nat) (U V : List Nat) (i : Nat) :=
  (coeff U i - coeff V i)/(S:ℝ)

def scaledAt (S : Nat) (U : List Nat) (i : Nat) := coeff U i/(S:ℝ)

theorem signed_eq {U V : List Nat} (S : Nat) (hl : U.length = V.length) :
    signed S U V = highPoly (range U.length) (signedAt S U V) id := by
  ext z
  rw [signed,terms,terms,← hl,← sum_sub_distrib,sum_div,highPoly]
  refine sum_congr rfl fun i _ => ?_
  simp only [signedAt,id_eq]
  ring

theorem unsigned_eq (U : List Nat) (S : Nat) :
    (fun z => evalAt z U/(S:ℝ)) = highPoly (range U.length) (scaledAt S U) id := by
  ext z
  rw [terms,sum_div,highPoly]
  refine sum_congr rfl fun i _ => ?_
  simp only [scaledAt,id_eq]
  ring

theorem curvature_cap {U : List Nat} {S : Nat} (w : Nat → ℝ)
    (hw : ∀ i, w i ≤ coeff U i/(S:ℝ)) {z : ℝ} (hz : 0 ≤ z) :
    highCurvature (range U.length) w id z ≤ evalAt z (slope (slope U))/S := by
  rw [highCurvature,second_eval,sum_div]
  refine sum_le_sum fun i _ => ?_
  simp only [id_eq]
  have h := mul_le_mul_of_nonneg_right (max_le (hw i) (by unfold coeff; positivity))
    (show 0 ≤ (i:ℝ)*((i-1:Nat):ℝ)*z^(i-2) by positivity)
  rw [div_mul_eq_mul_div] at h
  simpa only [mul_assoc] using h

def roundCurv (U : List Nat) (N i : Nat) :=
  run true (N*N) (N*N-i*i) (slope (slope U))

theorem curve_bound {U : List Nat} {S N i : Nat} (w : Nat → ℝ)
    (hw : ∀ j, w j ≤ coeff U j/(S:ℝ)) (hN : 0 < N) (hi : i ≤ N) :
    highCurvature (range U.length) w id (1-((i:ℝ)/N)^2) ≤
      (roundCurv U N i:ℝ)/S := by
  have h := run_hi (Nat.mul_pos hN hN) (N*N-i*i) (slope (slope U))
  rw [(grid_sq hN hi).2] at h
  have hz : 0 ≤ 1-((i:ℝ)/N)^2 :=
    sub_nonneg.2 (pow_le_one₀ (by positivity) ((div_le_one (by positivity : 0 < (N:ℝ))).2
      (Nat.cast_le.mpr hi)))
  exact (curvature_cap w hw hz).trans (div_le_div_of_nonneg_right h (by positivity))

#print axioms curve_bound
end Response.SATSign.Tagged.Packing
