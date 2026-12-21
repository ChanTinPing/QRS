module

public import TrueFourCycleEffectiveDuplicateOccupiedFlat
public import TrueFourCycleEffectiveSignedPrefixNativeEventually
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix Finset
open scoped Classical BigOperators
noncomputable section

theorem effective_proxy_flat_constant_grow (k r : ℕ) :
    (1+(k:ℝ)*10^k)*2^r ≤ 1+((k+r:ℕ):ℝ)*10^(k+r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ,←mul_assoc]
    refine (mul_le_mul_of_nonneg_right ih (by norm_num : 0≤(2:ℝ))).trans ?_
    rw [Nat.add_succ,pow_succ]
    push_cast
    have hP : (1:ℝ)≤10^(k+r) := one_le_pow₀ (by norm_num)
    have hN : 0≤((k:ℝ)+(r:ℝ))*10^(k+r) := by positivity
    nlinarith only [hP,hN]

/-- A fixed flat block may be lengthened to any larger fixed length.
The appended positive, or absolute, columns cost at most 2 each.
Thus the signed long-head threshold can exceed twice the bare repeat
block without a stronger spectral hypothesis. -/
theorem effective_proxy_flat_threshold_increase {I : Type*} [Fintype I] [DecidableEq I]
    (W : ℝ→Matrix I I ℝ) (k k' : ℕ) (hkk : k≤k')
    (hCol : ∀ t j,columnAbs (W t) j≤2)
    (hFlat : ∀ ts : List ℝ,ts.length=k → ∀ i j,
      |(ts.map W).prod i j|≤(1+(k:ℝ)*10^k)*(Fintype.card I:ℝ)⁻¹) :
    ∀ ts : List ℝ,ts.length=k' → ∀ i j,
      |(ts.map W).prod i j|≤(1+(k':ℝ)*10^k')*(Fintype.card I:ℝ)⁻¹ := by
  intro ts hts i j
  have hc : 0≤(1+(k:ℝ)*10^k)*(Fintype.card I:ℝ)⁻¹ := by positivity
  have H := effective_list_word_long_flat W k (by norm_num) hc hCol hFlat ts
    (hts.symm ▸ hkk) i j
  rw [hts] at H
  refine H.trans ?_
  rw [mul_right_comm]
  have he : k+(k'-k)=k' := Nat.add_sub_of_le hkk
  exact mul_le_mul_of_nonneg_right ((effective_proxy_flat_constant_grow k (k'-k)).trans_eq
    (by rw [he])) (by positivity)

#print axioms effective_proxy_flat_threshold_increase
end
end JSP960.TrueFourCycle
