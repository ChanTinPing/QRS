module

public import TrueFourCycleEffectiveRelativePortPerturbation
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset
open scoped BigOperators
noncomputable section

theorem effective_port_factor_bernstein_linear {δ : ℝ} (hδ : 0≤δ) (k : ℕ)
    (h2 : (1+δ)^k≤2) : (1+δ)^k-1≤2*(k:ℝ)*δ := by
  have hI (j : ℕ) : (1+δ)^j-1≤(j:ℝ)*δ*(1+δ)^j := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hPow : (1+δ)^j≤(1+δ)^(j+1) :=
        pow_le_pow_right₀ (by linarith) (by omega)
      have hExp : 0≤(1+δ)^j := by positivity
      calc
        _ = ((1+δ)^j-1)+δ*(1+δ)^j := by rw [pow_succ]; ring
        _ ≤ ((j:ℝ)*δ+δ)*(1+δ)^j := by
          have H := add_le_add_right ih (δ*(1+δ)^j)
          convert H using 1; ring
        _ ≤ _ := by
          push_cast
          rw [show (j:ℝ)*δ+δ=((j:ℝ)+1)*δ by ring]
          exact mul_le_mul_of_nonneg_left hPow (by positivity)
  refine (hI k).trans ?_
  convert mul_le_mul_of_nonneg_left h2 (by positivity : 0≤(k:ℝ)*δ) using 1
  ring

theorem effective_port_trim_shared_center_word {I : Type*} (s : Finset I) (a b : I→ℝ)
    {δ x y x' y' : ℝ} (hδ : 0≤δ) (h2 : (1+δ)^s.card≤2)
    (ha : ∀ i∈s,0≤a i) (hb : ∀ i∈s,0≤b i) (h : ∀ i∈s,|a i-b i|≤δ*b i)
    (hx : 0≤x) (hx' : 0≤x') (hy' : 0≤y') (hy₁ : y'≤1) (hyU : y≤1)
    (hX : |x'-x|≤δ*x) (hY : |y'-y|≤δ*y) :
    |(∏ i∈s,a i)*(x'*(1-y')) - (∏ i∈s,b i)*(x*(1-y))|≤
      (2*(s.card:ℝ)*δ*(1+δ)+2*δ)*x*(∏ i∈s,b i) := by
  let A := ∏ i∈s,a i
  let B := ∏ i∈s,b i
  let C := x*(1-y)
  let D := x'*(1-y')
  have hB : 0≤B := Finset.prod_nonneg hb
  have hD : 0≤D := mul_nonneg hx' (sub_nonneg.mpr hy₁)
  have hxC : x'≤(1+δ)*x := by linarith [(abs_le.mp hX).2]
  have hDc : D≤(1+δ)*x := by
    unfold D
    exact (mul_le_mul_of_nonneg_left (by linarith : 1-y'≤1) hx').trans_eq (mul_one _)|>.trans hxC
  have hAB : |A-B|≤(2*(s.card:ℝ)*δ)*B :=
    (effective_positive_word_relative_perturbation s a b hδ ha hb h).trans
      (mul_le_mul_of_nonneg_right (effective_port_factor_bernstein_linear hδ s.card h2) hB)
  have hCD : |D-C|≤2*δ*x :=
    effective_spoke_centre_relative_perturbation hδ hx hy' hy₁ hX hY hyU
  change |A*D-B*C|≤_
  calc
    _ = |(A-B)*D+B*(D-C)| := by congr 1; ring
    _ ≤ |A-B| *D+B* |D-C| := by
      refine (abs_add_le _ _).trans_eq ?_
      rw [abs_mul (A-B) D,abs_mul B (D-C),abs_of_nonneg hD,abs_of_nonneg hB]
    _ ≤ ((2*(s.card:ℝ)*δ)*B)*((1+δ)*x)+B*(2*δ*x) :=
      add_le_add (mul_le_mul hAB hDc hD (by positivity)) (mul_le_mul_of_nonneg_left hCD hB)
    _ = _ := by ring

#print axioms effective_port_trim_shared_center_word
end
end JSP960.TrueFourCycle

