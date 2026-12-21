module

public import TrueFourCycleLongInjectivePhysicalFlatBlock
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset Matrix
open scoped BigOperators
noncomputable section

theorem longInjective_pow_positive_small (δ : ℝ) (hδ : 0≤δ) (m : ℕ)
    (hm : (m:ℝ)*δ≤1/2) : (1+δ)^m≤1+2*(m:ℝ)*δ := by
  have H (m : ℕ) : (1+δ)^m*(1-(m:ℝ)*δ)≤1 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ]
      push_cast
      calc
        _ = (1+δ)^m*((1+δ)*(1-((m:ℝ)+1)*δ)) := by ring
        _ ≤ (1+δ)^m*(1-(m:ℝ)*δ) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          nlinarith only [mul_nonneg (show 0≤(m:ℝ)+1 by positivity) (sq_nonneg δ)]
        _ ≤ _ := ih
  have hPos : 0<1-(m:ℝ)*δ := by linarith
  refine ((le_div_iff₀ hPos).mpr (H m)).trans ?_
  apply (div_le_iff₀ hPos).mpr
  nlinarith only [hm,mul_nonneg (show 0≤(m:ℝ)*δ by positivity)
    (show 0≤1-2*(m:ℝ)*δ by linarith)]

theorem longInjective_pow_negative_small (δ : ℝ) (_hδ : 0≤δ) (hδ₁ : δ≤1)
    (m : ℕ) : 1-(m:ℝ)*δ≤(1-δ)^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ]
    push_cast
    have H := mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hδ₁)
    nlinarith only [H,mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) (sq_nonneg δ)]

theorem longInjective_relative_flat_linear {I : Type*} [Fintype I] [DecidableEq I]
    (K : Matrix I I ℝ) (hK : ∀ i j,0≤K i j) (hPow : ∀ k i j,0≤(K^k) i j)
    (ε δ c : ℝ) (hε : 0≤ε) (hε₁ : ε≤1) (hδ : 0≤δ) (hδ₁ : δ≤1) (hc : 0≤c)
    (hRow : ∀ i, |(∑ j,K i j)-1|≤ε) (m q : ℕ) (hSmall : (m:ℝ)*ε≤1/2)
    (hBase : ∀ i j, |(K^q) i j-c|≤δ*c) (x z : I) :
    |(K^(m+q)) x z-c|≤(δ+4*(m:ℝ)*ε)*c := by
  obtain ⟨hL,hU⟩ := longInjective_relative_flat_extend K hK hPow ε δ c hε hε₁ hδ hδ₁ hc
    hRow m q hBase x z
  have hLo := (mul_le_mul_of_nonneg_right (longInjective_pow_negative_small ε hε hε₁ m)
    (mul_nonneg (sub_nonneg.mpr hδ₁) hc)).trans hL
  have hHi := hU.trans (mul_le_mul_of_nonneg_right (longInjective_pow_positive_small ε hε m hSmall)
    (by positivity : 0≤(1+δ)*c))
  apply abs_le.mpr
  constructor
  · have H : 0≤δ*((m:ℝ)*ε)*c := by positivity
    have H' : 0≤((m:ℝ)*ε)*c := by positivity
    nlinarith only [hLo,H,H']
  · have H := mul_le_mul_of_nonneg_right hδ₁ (show 0≤2*(m:ℝ)*ε*c by positivity)
    nlinarith only [hHi,H]

end
end JSP960.TrueFourCycle
