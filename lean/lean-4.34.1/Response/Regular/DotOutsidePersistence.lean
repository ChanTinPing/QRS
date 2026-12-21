module

public import Response.Regular.Bonferroni
public import Mathlib.Tactic.Linarith
@[expose] public section

/-! Persistence of a strict occupancy sign as the fixed degree increases.
There is no use of graph-model monotonicity. -/

noncomputable section
namespace Response.Regular.DotOuter

theorem deficit_test_persists {k d : ℕ} {p : ℝ} (hk : 3 ≤ k) (hp : 0 < p)
    (cap : (k:ℝ)*p ≤ 1) (slender : 5*term₂ p k d ≤ term₁ p k d)
    (neg : Z p k d ^ 2 < q p k ^ d) :
    ∀ j, 5*term₂ p k (d+j) ≤ term₁ p k (d+j) ∧ Z p k (d+j)^2 < q p k^(d+j) := by
  have hkr : (3:ℝ) ≤ k := by exact_mod_cast hk
  have hp2 : 2*p ≤ 1 := le_trans (mul_le_mul_of_nonneg_right (by linarith) hp.le) cap
  have hp1 : p ≤ 1 := by linarith
  have hpow : ∀ m, 0 ≤ term₁ p k m := by
    intro m
    exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by linarith) _)
  have hq : 0 < q p k := by
    unfold q
    nlinarith [mul_le_mul_of_nonneg_right cap hp.le]
  have hcoeff : (1-3*p/4)^2 ≤ q p k := by
    unfold q
    nlinarith [mul_le_mul_of_nonneg_right cap hp.le,
      mul_le_mul_of_nonneg_right hp1 hp.le]
  intro j
  induction j with
  | zero => simpa using And.intro slender neg
  | succ j ih =>
    let m := d+j
    change 5*term₂ p k (m+1) ≤ term₁ p k (m+1) ∧
      Z p k (m+1)^2 < q p k^(m+1)
    have step1 : term₁ p k (m+1) = (1-p)*term₁ p k m := by
      unfold term₁
      rw [pow_succ]
      ring
    have step2 : term₂ p k (m+1) = (1-2*p)*term₂ p k m := by
      unfold term₂
      rw [pow_succ]
      ring
    have lean2 : 5*term₂ p k (m+1) ≤ term₁ p k (m+1) := by
      rw [step1,step2,← mul_assoc, mul_comm _ (1-2*p), mul_assoc]
      calc
        _ ≤ (1-2*p)*term₁ p k m :=
          mul_le_mul_of_nonneg_left ih.1 (by linarith)
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (hpow _)
    refine ⟨lean2,?_⟩
    have hY := (Y_bounds hp.le k m cap).2
    have hz := (Z_bounds hp.le k m cap).1
    have hz' := (Z_bounds hp.le k (m+1) cap).1
    have zpos : 0 ≤ Z p k m := by linarith [ih.1,hpow m]
    have znext : 0 ≤ Z p k (m+1) := by linarith [hpow (m+1)]
    have step : Z p k (m+1) ≤ (1-3*p/4)*Z p k m := by
      have hyq : Y p k m ≤ Z p k m/4 := by linarith [ih.1]
      have hh : Z p k (m+1) = Z p k m-p*(Z p k m-Y p k m) := by
        obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
        simpa [Nat.succ_eq_add_one] using Response.Regular.step p r m
      rw [hh]
      nlinarith [mul_le_mul_of_nonneg_left hyq hp.le]
    calc
      _ ≤ ((1-3*p/4)*Z p k m)^2 := pow_le_pow_left₀ znext step _
      _ ≤ q p k * Z p k m ^ 2 := by rw [mul_pow]; exact mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)
      _ < q p k * q p k ^ m := mul_lt_mul_of_pos_left ih.2 hq
      _ = _ := by rw [pow_succ,mul_comm]

#print axioms deficit_test_persists
end Response.Regular.DotOuter
