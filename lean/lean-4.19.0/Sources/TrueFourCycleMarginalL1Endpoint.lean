module

public import TrueFourCyclePrefixSignedGradientPairing
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Set
open scoped BigOperators
noncomputable section

theorem terminal_marginal_l1_from_forcing
    {I : Type*} [Fintype I] {S P b A c : ℝ}
    (hS : 0 ≤ S) (hP : 0 ≤ P) (hb : 0 ≤ b) (hSmall : P^2*b < 1) (hc : 0 ≤ c)
    (z : ℝ → I → ℝ) (Y : ℝ → ℝ) (m r : I → ℝ)
    (hX : Continuous (fun u => ∑ i, |z u i|))
    (hM0 : ∀ i, 0 ≤ m i) (hM : ∀ i, m i ≤ c*Real.exp (-S))
    (hR : ∀ i, r i-m i = m i*z S i)
    (hMain : ∀ u ∈ Icc 0 S,
      (∑ i, |z u i|) ≤ P * (A * Real.exp u + Y u))
    (hAux : ∀ u ∈ Icc 0 S,
      Y u ≤ P * (A * Real.exp u + b * ∫ v in (0:ℝ)..u, (u-v)*(∑ i, |z v i|))) :
    (∑ i, |r i-m i|) ≤ c*((P+P^2)*A/(1-P^2*b)) := by
  classical
  let g := fun i => if 0≤r i-m i then (1:ℝ) else -1
  have hg (i : I) : |g i|≤1 := by unfold g; split <;> norm_num
  have h := terminal_marginal_weighted_test_from_forcing hS hP hb hSmall hc
    (show (0:ℝ)≤1 by norm_num) z Y m r g hX hM0 hM hR hg hMain hAux
  have hG (i : I) : g i*(r i-m i)=|r i-m i| := by
    by_cases hi : 0≤r i-m i
    · simp only [g,ite_eq_left hi,one_mul,abs_of_nonneg hi]
    · simp only [g,ite_eq_right hi,neg_one_mul,abs_of_neg (lt_of_not_ge hi)]
  simp_rw [hG] at h
  rw [abs_of_nonneg (Finset.sum_nonneg fun i _=>abs_nonneg _),mul_one] at h
  exact h

#print axioms terminal_marginal_l1_from_forcing
end
end JSP960.TrueFourCycle
