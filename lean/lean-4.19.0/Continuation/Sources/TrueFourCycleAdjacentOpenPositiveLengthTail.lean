module

-- Source-only. Positive factorial cost, after real paths have been quotiented by words.
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset Filter
open scoped BigOperators Topology
noncomputable section

/-- Tail for the two ordered outer arms and the independently ordered
duplicated middle. The middle is bounded by a single factorial here;
that does not identify the two middle clock vectors. -/
theorem adjacent_open_positive_word_length_tail
    (r m : ℕ) {A B C : ℝ} (hA : 0≤A) (hB : 0≤B) (hC : 0≤C) :
    (∑ i ∈ range r,∑ j ∈ range r,∑ k ∈ range r,
      if m ≤ i+j+k then (A^i/(i.factorial:ℝ))*(B^j/(j.factorial:ℝ))*
        (C^k/((k.factorial:ℝ)^2)) else 0)≤
    Real.exp (2*(A+B+C))/(2:ℝ)^m := by
  let θ := ((2:ℝ)^m)⁻¹
  let f (i : ℕ) := (2*A)^i/(i.factorial:ℝ)
  let g (j : ℕ) := (2*B)^j/(j.factorial:ℝ)
  let h (k : ℕ) := (2*C)^k/(k.factorial:ℝ)
  have hΦ (i j k : ℕ) :
      (if m ≤ i+j+k then (A^i/(i.factorial:ℝ))*(B^j/(j.factorial:ℝ))*
        (C^k/((k.factorial:ℝ)^2)) else 0)≤θ*(f i*g j*h k) := by
    by_cases hm : m ≤ i+j+k
    · rw [ite_eq_left hm]
      have hf : (1:ℝ)≤(k.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos k
      have hf₀ : (0:ℝ)<(k.factorial:ℝ) := zero_lt_one.trans_le hf
      have hpow : (2:ℝ)^m≤(2:ℝ)^(i+j+k) := pow_le_pow_right₀ (by norm_num) hm
      calc
        _ ≤ (A^i/(i.factorial:ℝ))*(B^j/(j.factorial:ℝ))*(C^k/(k.factorial:ℝ)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact div_le_div_of_nonneg_left (pow_nonneg hC _) hf₀ (by nlinarith)
        _ ≤ (θ*(2:ℝ)^(i+j+k))*((A^i/(i.factorial:ℝ))*(B^j/(j.factorial:ℝ))*
            (C^k/(k.factorial:ℝ))) := by
          have hOne : 1≤θ*(2:ℝ)^(i+j+k) := by
            unfold θ
            rw [inv_mul_eq_div]
            exact (one_le_div (by positivity)).mpr hpow
          exact le_mul_of_one_le_left (by positivity) hOne
        _ = _ := by
          dsimp only [f,g,h]
          simp only [mul_pow,pow_add]
          ring
    · rw [ite_eq_right hm]
      unfold θ f g h
      positivity
  have hf : (∑ i ∈ range r,f i)≤Real.exp (2*A) :=
    Real.sum_le_exp_of_nonneg (by positivity : 0≤2*A) r
  have hg : (∑ j ∈ range r,g j)≤Real.exp (2*B) :=
    Real.sum_le_exp_of_nonneg (by positivity : 0≤2*B) r
  have hh : (∑ k ∈ range r,h k)≤Real.exp (2*C) :=
    Real.sum_le_exp_of_nonneg (by positivity : 0≤2*C) r
  calc
    _ ≤ ∑ i ∈ range r,∑ j ∈ range r,∑ k ∈ range r,θ*(f i*g j*h k) :=
      Finset.sum_le_sum (fun i _=>Finset.sum_le_sum (fun j _=>Finset.sum_le_sum (fun k _=>hΦ i j k)))
    _ = θ*((∑ i ∈ range r,f i)*(∑ j ∈ range r,g j)*(∑ k ∈ range r,h k)) := by
      have hExpose :
          (∑ i ∈ range r,∑ j ∈ range r,∑ k ∈ range r,θ*(f i*g j*h k)) =
          θ*(∑ i ∈ range r,∑ j ∈ range r,∑ k ∈ range r,f i*g j*h k) := by
        simp only [Finset.mul_sum]
      rw [hExpose]
      congr 1
      symm
      rw [mul_assoc, Finset.sum_mul (range r) f]
      apply Finset.sum_congr rfl
      intro i _
      rw [←mul_assoc, Finset.mul_sum (range r) g (f i),
        Finset.sum_mul (range r) (fun j => f i * g j)]
      apply Finset.sum_congr rfl
      intro j _
      exact Finset.mul_sum (range r) h (f i * g j)
    _ ≤ θ*(Real.exp (2*A)*Real.exp (2*B)*Real.exp (2*C)) := by
      unfold θ
      gcongr
    _ = _ := by
      unfold θ
      rw [←Real.exp_add,←Real.exp_add,show 2*A+2*B+2*C=2*(A+B+C) by ring,
        mul_comm,←div_eq_mul_inv]

/-- Exponential cutoff bookkeeping, including polynomially many physical anchors. -/
theorem adjacent_open_length_tail_arbitrary_power (a b : ℝ) :
    ∀ᶠ n : ℕ in atTop,∀ m : ℕ,
      (Real.log (n:ℝ))^2 ≤ m →
      Real.exp (a*Real.log (n:ℝ))/(2:ℝ)^m≤(n:ℝ)^(-b) := by
  have hL := Real.log_pos (by norm_num : (1:ℝ)<2)
  have hNat := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (Real.tendsto_log_atTop.eventually_ge_atTop (max 0 ((a+b)/Real.log 2)))
  filter_upwards [hNat,eventually_ge_atTop (1:ℕ)] with n hLarge hn m hm
  have hn' : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hLog : 0≤Real.log (n:ℝ) := (le_max_left _ _).trans hLarge
  have hAB : a+b≤Real.log (n:ℝ)*Real.log 2 := by
    exact (div_le_iff₀ hL).mp ((le_max_right _ _).trans hLarge)
  have hMajor : (a+b)*Real.log (n:ℝ)≤(m:ℝ)*Real.log 2 := by
    nlinarith only [mul_le_mul_of_nonneg_right hAB hLog,
      mul_le_mul_of_nonneg_right hm hL.le]
  have h₂ : (2:ℝ)^m=Real.exp ((m:ℝ)*Real.log 2) := by
    rw [Real.exp_natCast_mul,Real.exp_log (by norm_num : (0:ℝ)<2)]
  rw [h₂,←Real.exp_sub,Real.rpow_def_of_pos hn']
  exact Real.exp_le_exp.mpr (by nlinarith only [hMajor])

#print axioms adjacent_open_positive_word_length_tail
#print axioms adjacent_open_length_tail_arbitrary_power
end
end JSP960.TrueFourCycle
