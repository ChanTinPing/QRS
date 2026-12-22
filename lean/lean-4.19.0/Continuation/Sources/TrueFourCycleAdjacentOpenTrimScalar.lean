module

-- Source-only: exact centered deficit, joint and copied sectors have the same linear-size short bill.
public import TrueFourCycleAdjacentOpenCovarianceLong
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Finset
open scoped Classical BigOperators
noncomputable section

theorem adjacent_port_power_sub_one (m : ℕ) {ε : ℝ} (hε : 0≤ε) :
    (1+ε)^m-1≤(m:ℝ)*ε*(1+ε)^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hB : 1≤1+ε := by linarith
    calc
      _=((1+ε)^m-1)+ε*(1+ε)^m := by rw [pow_succ]; ring
      _≤(m:ℝ)*ε*(1+ε)^m+ε*(1+ε)^m := add_le_add_left ih _
      _=((m:ℝ)+1)*ε*(1+ε)^m := by ring
      _≤((m:ℝ)+1)*ε*(1+ε)^(m+1) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB (by omega)) (by positivity)
      _=_ := by norm_cast

theorem adjacent_open_short_trim_coefficients (M : ℕ) (hM : 1≤M)
    {ε : ℝ} (hε : 0≤ε) (hε₁ : ε≤1) (hSmall : (1+ε)^(M-1)≤2) :
    2*((M-1:ℕ):ℝ)*ε*(1+ε)+2*ε≤20*(M:ℝ)*ε ∧
    (1+ε)^M-1≤20*(M:ℝ)*ε ∧
    ((1+ε)^M)^2-1≤20*(M:ℝ)*ε := by
  let b := (1+ε)^M
  have hOne : 1≤b := one_le_pow₀ (by linarith only [hε])
  have hPow : b=(1+ε)^(M-1)*(1+ε) := by
    unfold b
    conv_lhs => rw [show M=(M-1)+1 by omega,pow_succ]
  have hMax : b≤4 := hPow.le.trans ((mul_le_mul hSmall
    (show 1+ε≤2 by linarith only [hε₁]) (by positivity) (by norm_num)).trans_eq (by norm_num))
  have hh : b-1≤4*(M:ℝ)*ε := by
    refine (adjacent_port_power_sub_one M hε).trans ?_
    exact (mul_le_mul_of_nonneg_left hMax (by positivity : 0≤(M:ℝ)*ε)).trans_eq (by ring)
  have hC : (((M-1:ℕ):ℝ))≤(M:ℝ)-1 := by
    have hN : M-1+1=M := by omega
    have hR : (((M-1:ℕ):ℝ))+1=(M:ℝ) := by exact_mod_cast hN
    linarith only [hR]
  constructor
  · have hh' : 2*((M-1:ℕ):ℝ)*ε*(1+ε)≤4*((M:ℝ)-1)*ε := by
      calc
        _≤2*((M-1:ℕ):ℝ)*ε*2 := mul_le_mul_of_nonneg_left (by linarith only [hε₁]) (by positivity)
        _=4*((M-1:ℕ):ℝ)*ε := by ring
        _≤_ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC (by norm_num)) hε
    have h₀ : (0:ℝ)≤(M:ℝ)*ε := by positivity
    nlinarith only [hh',h₀,hε]
  constructor
  · exact hh.trans (by nlinarith only [mul_nonneg (Nat.cast_nonneg M) hε])
  · change b^2-1≤20*(M:ℝ)*ε
    rw [show b^2-1=(b-1)*(b+1) by ring]
    refine (mul_le_mul hh (show b+1≤5 by linarith only [hMax]) (by linarith only [hOne])
      (by positivity : (0:ℝ)≤4*(M:ℝ)*ε)).trans_eq ?_
    ring

/-- Use the same positive per-word budget in both old and new row
estimates, but a short *difference* pays only O(L ε). -/
theorem adjacent_open_short_trim_bill_linear {L : ℕ}
    (ν : EffectivePathLifeKey L→Measure ℝ) (t s : ℝ) {ε : ℝ}
    (hε : 0≤ε) (hε₁ : ε≤1)
    (hSmall : (1+ε)^(Fintype.card (EffectivePathLifeKey L)-1)≤2) :
    adjacentOpenTrimBill ν t s ε≤
      (20*(Fintype.card (EffectivePathLifeKey L):ℝ)*ε)*adjacentOpenPositiveProbeMass ν t s := by
  let M := Fintype.card (EffectivePathLifeKey L)
  have hM : 1≤M := by
    unfold M
    simp only [EffectivePathLifeKey,Fintype.card_sum,Fintype.card_fin]
    omega
  obtain ⟨hS,hJ,hR⟩ := adjacent_open_short_trim_coefficients M hM hε hε₁ hSmall
  unfold adjacentOpenTrimBill adjacentOpenPositiveProbeMass
  dsimp only
  simp only [Finset.mul_sum,←Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun k _=>Finset.sum_le_sum (fun l _=>?_))
  conv_rhs => rw [mul_add]
  apply add_le_add
  · by_cases h₁ : k.val+l.val=L
    · have h₂ : k.val+l.val≠L+1 := by omega
      simp only [ite_eq_left h₁,ite_eq_right h₂,ite_eq_left (show k.val+l.val=L ∨ k.val+l.val=L+1 from Or.inl h₁),add_zero]
      exact mul_le_mul_of_nonneg_right hS ENNReal.toReal_nonneg
    · by_cases h₂ : k.val+l.val=L+1
      · simp only [ite_eq_right h₁,ite_eq_left h₂,ite_eq_left (show k.val+l.val=L ∨ k.val+l.val=L+1 from Or.inr h₂),zero_add]
        exact mul_le_mul_of_nonneg_right hJ ENNReal.toReal_nonneg
      · simp [h₁,h₂]
  · by_cases h : L+1≤k.val+l.val
    · simp only [ite_eq_left h]
      exact mul_le_mul_of_nonneg_right hR (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    · simp [h]

#print axioms adjacent_open_short_trim_bill_linear
end
end JSP960.TrueFourCycle
