module

public import Response.Regular.Bonferroni
@[expose] public section

noncomputable section
namespace Response.Regular

def colourGap (F : ℕ → ℕ → ℝ) (r j : ℕ) := F (r+1) j - F r j

theorem gap_succ {F : ℕ → ℕ → ℝ} {p : ℝ} (f : evolves p F) (r j : ℕ) :
    colourGap F (r+1) (j+1) = (1-(r+2:ℝ)*p)*colourGap F (r+1) j +
      (r+1:ℝ)*p*colourGap F r j := by
  unfold colourGap
  rw [f (r+1),f r,Nat.cast_succ]
  ring

theorem gap_Z {p : ℝ} (hp : 0 ≤ p) (r j : ℕ) (cap : (r+1:ℝ)*p ≤ 1) :
    0 ≤ colourGap (Z p) r j := by
  induction j generalizing r with
  | zero =>
    cases r <;> simp [colourGap,Z,hit]
  | succ j ih =>
    cases r with
    | zero =>
      unfold colourGap
      have h := ih 0 cap
      simp only [colourGap,Z,hit,Nat.cast_zero,zero_add,one_mul] at h cap ⊢
      nlinarith
    | succ r =>
      rw [gap_succ (evolves_Z p)]
      rw [Nat.cast_succ] at cap
      exact add_nonneg (mul_nonneg (by linarith) (ih _ (by simpa using cap)))
        (mul_nonneg (by positivity) (ih r (by nlinarith)))

theorem gap_Y {p : ℝ} (hp : 0 ≤ p) (r j : ℕ) (cap : (r+1:ℝ)*p ≤ 1) :
    colourGap (Y p) r j ≤ r*(1-2*p)^j := by
  induction j generalizing r with
  | zero =>
    match r with
    | 0 | 1 => norm_num [colourGap,Y,Z,hit]
    | r+2 => simp [colourGap,Y,Z,hit]; positivity
  | succ j ih =>
    cases r with
    | zero => simp [colourGap,Y,Z,hit]
    | succ r =>
      rw [gap_succ (evolves_Y p)]
      rw [Nat.cast_succ] at cap
      have b := add_le_add
        (mul_le_mul_of_nonneg_left (ih (r+1) (by simpa using cap))
          (show 0 ≤ 1-(r+2:ℝ)*p by linarith))
        (mul_le_mul_of_nonneg_left (ih r (by nlinarith))
          (show 0 ≤ (r+1:ℝ)*p by positivity))
      exact b.trans_eq (by rw [Nat.cast_succ,pow_succ]; ring)

theorem anti_Z {p q : ℝ} (hp : 0 ≤ p) (pq : p ≤ q) (r j : ℕ) (cap : r*q ≤ 1) :
    Z q r j ≤ Z p r j := by
  induction j generalizing r with
  | zero => cases r <;> simp [Z,hit]
  | succ j ih =>
    cases r with
    | zero => simp [Z,hit]
    | succ r =>
      rw [evolves_Z q r j,evolves_Z p r j]
      have a := ih _ cap
      rw [Nat.cast_succ] at cap
      have b := ih r (by nlinarith)
      have c := gap_Z hp r j ((mul_le_mul_of_nonneg_left pq (by positivity)).trans cap)
      unfold colourGap at c
      linarith only [mul_le_mul_of_nonneg_left a (sub_nonneg.mpr cap),
        mul_le_mul_of_nonneg_left b (show 0 ≤ (r+1:ℝ)*q by
          exact mul_nonneg (by positivity) (hp.trans pq)),
        mul_nonneg (mul_nonneg (show 0 ≤ (r+1:ℝ) by positivity) (sub_nonneg.mpr pq)) c]

end Response.Regular
