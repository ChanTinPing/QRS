module

public import Response.Regular.RegularSum
public import Response.Regular.ScaleProfile
@[expose] public section

noncomputable section
namespace Response.Regular
variable {C : Type*} [Fintype C] [DecidableEq C] {U V k : ℝ}

def normFactor (C : Type*) [Fintype C] [DecidableEq C] (q : ℕ) (k U : ℝ) :=
  q * (subMass (hardSet C) (hardSet C) (1/k) * (1/k * (150000*U)))

theorem normFactor_pos (C : Type*) [Fintype C] [DecidableEq C]
    (q : ℕ) (hk : 0 < k) (hu : 0 ≤ U) : 0 ≤ normFactor C q k U := by
  unfold normFactor subMass
  positivity

theorem profile_moments (hk : 0 < k) {v : Labels C → ℝ} (q : ℕ)
    (s : squareProfile v (150000*U*V^2) (150000*V^2)) :
    let W := normFactor C q k U
    lineMomentBound q (1/k) v ≤ W*V^2 ∧
    colMomentBound q (1/k) v ≤ W*V^2 ∧
    cellMomentBound q (1/k) v ≤ W*q*(1/k*V^2) := by
  intro W
  have n : 0 ≤ subMass (hardSet C) (hardSet C) (1/k) := by unfold subMass; positivity
  have w (x : ℝ) (h : x ≤ 150000*U*V^2) :
      q*(subMass (hardSet C) (hardSet C) (1/k) * (1/k*x)) ≤ W*V^2 := by
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 1/k)) n) (Nat.cast_nonneg q)).trans_eq ?_
    unfold W normFactor; ring
  refine ⟨w _ s.1,w _ s.2.1,?_⟩
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left s.2.2.1 (sq_nonneg (1/k))) n) (sq_nonneg (q:ℝ))).trans_eq ?_
  unfold W normFactor; ring

theorem base_moments (hk : 1 ≤ k) (hu : 0 ≤ U) {v : Labels C → ℝ} (q : ℕ)
    (s : squareProfile v (150000*U*V^2) (150000*V^2)) :
    baseMomentBound q (1/k) v ≤ (8+2*(q:ℝ))*normFactor C q k U*V^2 := by
  have p : 0 < k := by linarith
  obtain ⟨l,r,c⟩ := profile_moments p q s
  have n := normFactor_pos C q p hu
  have h := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (sq_nonneg V)
    (one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1) hk |>.trans (by norm_num)))
    (show 0 ≤ normFactor C q k U*q by positivity)
  unfold baseMomentBound
  linarith only [l,r,c,h]

end Response.Regular
