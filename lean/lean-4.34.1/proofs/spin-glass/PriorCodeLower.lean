module

public import PriorCodeEnergy
public import ChainBoundary
@[expose] public section

/-!
# Uniform code priors, with simultaneous reversal included

The entropy cost in the lower bound is at most L, using only the number
of possible spin configurations.
-/

namespace PriorCode
open SpinChain Real MeasureTheory FiniteField FVTerminal
noncomputable section
variable {L m : ℕ} {β σ : ℝ} {per : Bool}

def prior (c : Spin m → Spin L) (s : Spin L) : ℝ :=
  if ∃ x, s = plant c x ∨ s = ChainBoundary.flip L (plant c x) then 1 else 0

theorem prior_range (c : Spin m → Spin L) (s : Spin L) :
    prior c s = 0 ∨ prior c s = 1 := by unfold prior; split <;> simp

theorem prior_nonneg (c : Spin m → Spin L) (s : Spin L) :
    0 ≤ prior c s := by unfold prior; split <;> norm_num

theorem prior_one (c : Spin m → Spin L) (x : Spin m) : prior c (plant c x) = 1 :=
  ite_eq_left ⟨x,Or.inl rfl⟩

theorem prior_total (c : Spin m → Spin L) : ∑ s, prior c s ≠ 0 :=
  ne_of_gt (lt_of_lt_of_le (show 0 < prior c (plant c (fun _ => true)) by rw [prior_one]; norm_num)
    (Finset.single_le_sum (fun s _ => prior_nonneg c s) (Finset.mem_univ _)))

theorem prior_symm (c : Spin m → Spin L) (s : Spin L) :
    prior c (ChainBoundary.flip L s) = prior c s := by
  have hi (x : Spin L) : ChainBoundary.flip L (ChainBoundary.flip L x) = x := by
    ext i; simp [ChainBoundary.flip]
  unfold prior
  have he (x : Spin L) : ChainBoundary.flip L s = x ↔ s = ChainBoundary.flip L x :=
    ⟨fun h => by rw [← h,hi],fun h => by rw [h,hi]⟩
  simp only [he,hi,or_comm]

private theorem flipped (x y : Spin L) :
    raw (ChainBoundary.flip L x) y = -raw x y := by
  unfold raw
  simp only [site, ChainBoundary.flip_sign, neg_mul, Finset.sum_neg_distrib]

private theorem flipped' (x y : Spin L) :
    raw x (ChainBoundary.flip L y) = -raw x y := by
  unfold raw
  simp only [site, ChainBoundary.flip_sign, mul_neg, Finset.sum_neg_distrib]

private theorem flip_bond (x : Spin L) (e : Edge L) :
    bond (ChainBoundary.flip L x) e = bond x e := by
  simp only [bond,ChainBoundary.flip_sign,neg_mul,mul_neg,neg_neg]

theorem prior_good (hL : 128 ≤ L) (hm : 128*m ≤ L) {c : Spin m → Spin L}
    (hc : ∀ i j, i ≠ j → |raw (c i) (c j)| < (L:ℝ)/4) : Good (prior c) := by
  have h (s : Spin L) (hs : prior c s ≠ 0) :
      ∃ x, s = plant c x ∨ s = ChainBoundary.flip L (plant c x) := by
    unfold prior at hs
    split at hs
    · assumption
    · contradiction
  intro s u hs hu
  obtain ⟨x,hx⟩ := h s hs
  obtain ⟨y,hy⟩ := h u hu
  by_cases he : x = y
  · subst y
    right
    intro e
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> simp only [flip_bond]
  · left
    have hh := separated hL hm hc x y he
    rw [overlap_eq,abs_div] at hh
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;>
      simpa only [overlap_eq,abs_div,flipped,flipped',abs_neg] using hh

private theorem entropy (c : Spin m → Spin L) (s : Spin L) (hs : prior c s = 1)
    (β : ℝ) (X : Spin L → ℝ) :
    β * X s - L ≤ β * Covariance.mean (Covariance.law (prior c) X β) X := by
  let q := Covariance.law (prior c) X β
  let Z := Covariance.norm (prior c) X β
  have hz : 0 < Z := Covariance.norm_pos (prior_nonneg c) (prior_total c) _ _
  have hz' : exp (β * X s) ≤ Z := by
    have h := Finset.single_le_sum (s := Finset.univ) (f := Covariance.ray (prior c) X β)
      (fun i _ => mul_nonneg (prior_nonneg c i) (exp_pos _).le) (Finset.mem_univ s)
    rwa [Covariance.ray,hs,one_mul] at h
  have hq : ∑ y, q y = 1 := Covariance.law_total (prior_nonneg c) (prior_total c) _ _
  have hh (y : Spin L) :
      q y * ((β * X s - L + 1) - β * X y) ≤ exp (-(L:ℝ)) := by
    have ht : 0 ≤ q y := div_nonneg (mul_nonneg (prior_nonneg c y) (exp_pos _).le) hz.le
    refine le_trans (mul_le_mul_of_nonneg_left
      (by linarith [add_one_le_exp (β * X s - β * X y - L)] :
        β * X s - L + 1 - β * X y ≤ exp (β * X s - β * X y - L)) ht) ?_
    change prior c y * exp (β * X y) / Z * _ ≤ _
    rw [div_mul_eq_mul_div,div_le_iff₀ hz, mul_assoc, ← exp_add]
    rw [show β * X y + (β * X s - β * X y - L) = -(L:ℝ) + β * X s by ring,exp_add]
    have hp : prior c y ≤ 1 := by rcases prior_range c y with h|h <;> norm_num [h]
    exact (mul_le_of_le_one_left (by positivity) hp).trans
      (mul_le_mul_of_nonneg_left hz' (exp_pos _).le)
  have hh' := Finset.sum_le_sum (s := Finset.univ) fun y _ => hh y
  simp only [mul_sub,mul_left_comm (q _) β,Finset.sum_sub_distrib,← Finset.mul_sum,
    ← Finset.sum_mul,hq,one_mul,Finset.sum_const,nsmul_eq_mul,Finset.card_univ] at hh'
  have hc : (Fintype.card (Spin L) : ℝ) ≤ exp L := by
    rw [show Fintype.card (Spin L) = 2^L by simp [Spin]]
    push_cast
    rw [← mul_one (L:ℝ),exp_natCast_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [add_one_le_exp 1]) _
  have ht := mul_le_mul_of_nonneg_right hc (exp_pos (-(L:ℝ))).le
  rw [← exp_add,add_neg_cancel,exp_zero] at ht
  change β * X s - L ≤ β * ∑ y, q y * X y
  linarith

theorem lower (h : 2*m ≤ L) (c : Spin m → Spin L) (β σ : ℝ) (per : Bool) :
    β * (m * gain) - L ≤ β * ∫ g, thermal per β σ (prior c) g ∂std (Edge L) := by
  have hh := chosen h c per σ
  have hi : Integrable (thermal per β σ (prior c)) (std (Edge L)) :=
    thermal_int (prior_nonneg c) (prior_total c)
  have hu := integral_mono ((hh.1.const_mul β).sub (integrable_const (L:ℝ)))
    (hi.const_mul β) (fun g => entropy c _ (prior_one c (bits h g)) β (energy per σ g))
  erw [integral_sub (hh.1.const_mul β) (integrable_const _), integral_const_mul, integral_const,
    probReal_univ, one_smul, integral_const_mul, hh.2] at hu
  exact hu

end
end PriorCode
