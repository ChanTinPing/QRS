module

public import Response.SATSign.OrbitTangentSound
public import Response.SATSign.FiniteResponse
@[expose] public section

namespace Response.SATSign
open Finset

/-- Fusing two signed packed factors costs at most twice the radix scale.
The bound does not require the coefficient to be positive. -/
theorem product_floor_error {a b : ℝ} {A B V : ℤ}
    (ha : |a|≤(V:ℝ)) (hb : |b|≤(V:ℝ))
    (haL : (A:ℝ)≤a) (haU : a<(A:ℝ)+1)
    (hbL : (B:ℝ)≤b) (hbU : b<(B:ℝ)+1) :
    |a*b-(A:ℝ)*(B:ℝ)|≤2*(V:ℝ) := by
  have hVL : 0≤(V:ℝ) := (abs_nonneg a).trans ha
  have hInt : |(A:ℝ)|≤(V:ℝ) := by
    have h1 : A≤V := by exact_mod_cast haL.trans (abs_le.mp ha).2
    have h2 : -V≤A := by
      have hh : ((-V:ℤ):ℝ)<((A+1:ℤ):ℝ) := by push_cast; exact (abs_le.mp ha).1.trans_lt haU
      have hh' : -V<A+1 := by exact_mod_cast hh
      omega
    exact abs_le.mpr ⟨by exact_mod_cast h2,by exact_mod_cast h1⟩
  have h₁ : |a-(A:ℝ)|≤1 := by rw [abs_of_nonneg (sub_nonneg.mpr haL)]; linarith
  have h₂ : |b-(B:ℝ)|≤1 := by rw [abs_of_nonneg (sub_nonneg.mpr hbL)]; linarith
  rw [show a*b-(A:ℝ)*(B:ℝ)=(a-(A:ℝ))*b+(A:ℝ)*(b-(B:ℝ)) by ring]
  have hs := abs_add_le ((a-(A:ℝ))*b) ((A:ℝ)*(b-(B:ℝ)))
  simp only [abs_mul] at hs
  have h₃ := mul_le_mul h₁ hb (abs_nonneg _) (by norm_num : (0:ℝ)≤1)
  have h₄ := mul_le_mul hInt h₂ (abs_nonneg _) hVL
  linarith

/-- The shared deviation is charged only against the packed column totals,
plus a per-row rounding allowance whose magnitude does not depend on those
totals. This is sound even if all of a column's real coefficients cancel. -/
theorem collected_product_floor {ι κ : Type*} [Fintype ι] [Fintype κ]
    {V : ℤ} (hV : 0<V) (A B : ι → κ → ℤ) (a b : ι → κ → ℝ)
    (ha : ∀ i j, |a i j|≤(V:ℝ)) (hb : ∀ i j, |b i j|≤(V:ℝ))
    (hA : ∀ i j, (A i j:ℝ)≤a i j ∧ a i j<(A i j:ℝ)+1)
    (hB : ∀ i j, (B i j:ℝ)≤b i j ∧ b i j<(B i j:ℝ)+1)
    (v r : κ → ℝ) (hv : ∀ j, |v j|≤r j) :
    |∑ i,∑ j,a i j*b i j*v j| ≤
      ∑ j, (|∑ i,(A i j:ℝ)*(B i j:ℝ)|+2*(V:ℝ)*(Fintype.card ι))*r j := by
  rw [sum_comm]
  have hh (j : κ) := abs_sum_le_sum_abs
    (fun i : ι => a i j*b i j-(A i j:ℝ)*(B i j:ℝ)) univ
  have hcol (j : κ) : |∑ i,a i j*b i j| ≤
      |∑ i,(A i j:ℝ)*(B i j:ℝ)|+2*(V:ℝ)*(Fintype.card ι) := by
    rw [show (∑ i,a i j*b i j) = (∑ i,(A i j:ℝ)*(B i j:ℝ)) +
        ∑ i,(a i j*b i j-(A i j:ℝ)*(B i j:ℝ)) by rw [sum_sub_distrib]; ring]
    have hsum : (∑ i, |a i j*b i j-(A i j:ℝ)*(B i j:ℝ)|) ≤ 2*(V:ℝ)*(Fintype.card ι) := by
      rw [mul_comm (2*(V:ℝ)), ← nsmul_eq_mul, ← card_univ,← sum_const]
      exact sum_le_sum fun i _ => product_floor_error (ha i j) (hb i j)
        (hA i j).1 (hA i j).2 (hB i j).1 (hB i j).2
    exact (abs_add_le _ _).trans (add_le_add_right (le_trans (hh j) hsum) _)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  rw [← sum_mul,abs_mul]
  exact mul_le_mul (hcol j) (hv j) (abs_nonneg _) ((abs_nonneg _).trans (hcol j))

end Response.SATSign
