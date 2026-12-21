module

public import Response.Regular.SoftEnvelope
public import Response.Regular.DefectiveAvoidance
@[expose] public section

open Real
noncomputable section
namespace Response.Regular

structure SoftRates (k A d h z y : ℝ) : Prop where
  hz : 1 ≤ z
  hy : 1 ≤ y
  power : z^4 ≤ y^64
  low : z*A * exp (-d*((1/2-1/10^15)/k-32*h)) ≤ 1
  high : z*A * exp (-d*((1-1/10^15)/k-32*h)) ≤ 1/k
  tail : k*((1+y*A)^2*exp (-d*((9/10)/k))) ≤ 1
  multiplier : 1+y*A ≤ y^2

variable {C : Type*} [Fintype C] [DecidableEq C]
variable {k A d h z y : ℝ}

theorem soft_activity (a : Labels C) (p : Labels C → ℝ) (np : ∀ i, 0 ≤ p i)
    (norm : ∑ i, p i = 1) (card : (Fintype.card C:ℝ) = k) (hk : 0 < k)
    (ha : 0 ≤ A) (hd : 0 ≤ d) (hh : 0 ≤ h)
    (r : SoftRates k A d h z y)
    (l : SoftEnvelope Prod.fst p (alternatives a.1) k)
    (m : SoftEnvelope Prod.snd p (alternatives a.2) k)
    (cap : ∀ i ∈ alternatives a.1, ∀ j ∈ alternatives a.2, p (i,j) ≤ h) :
    z^(pairDegree a) * (∑ I ∈ starSets a.1, ∑ J ∈ starSets a.2,
      A^(I.card+J.card)*exp (-d*(1-avoidPair Prod.fst Prod.snd p I J))) ≤
      exp (1+10^16) * exp (1+10^16) + 2*exp 1 := by
  have cap' (i) (hi : i ∈ alternatives a.1) (j) (hj : j ∈ alternatives a.2) :
      (∑ l : Labels C, if l.1 = i ∧ l.2 = j then p l else 0) ≤ h := by
    simpa [Fintype.sum_prod_type,ite_and] using cap i hi j hj
  have s : pairDegree a ≤ 4 := by
    rcases a with ⟨i,j⟩
    cases i <;> cases j <;> simp [pairDegree,missingDegree]
  refine (two_activities a p norm ha hd hh r.hz r.hy
    ((pow_le_pow_right₀ r.hz s).trans r.power) cap').trans ?_
  have su (i : Option C) : alternatives i ⊆ hardSet C := Finset.erase_subset _ _
  have size (i : Option C) : ((alternatives i).card:ℝ) ≤ k := by
    have w := Finset.card_le_card (su i)
    rw [hard_card] at w
    rw [← card]
    exact_mod_cast w
  obtain ⟨l0,⟨R,rs,lr⟩,⟨B,bs,lb⟩⟩ := envelope_floors hk l
  obtain ⟨m0,⟨T,ts,mt⟩,⟨D,ds,md⟩⟩ := envelope_floors hk m
  have n := zero_le_one.trans r.hz
  have u := zero_le_one.trans r.hy
  refine add_le_add (mul_le_mul
    (marked_product _ _ _ R (mul_nonneg n ha) hd hk (size _) rs l0 lr r.low r.high)
    (marked_product _ _ _ T (mul_nonneg n ha) hd hk (size _) ts m0 mt r.low r.high)
    (by unfold markedWeight; positivity) (exp_pos _).le) ?_
  have w := defective_avoidance Prod.fst Prod.snd p np norm (su a.1) (su a.2)
    B D lb md (mul_nonneg u ha) hd
  rw [hard_card,card] at w
  have yp : 0 < y := zero_lt_one.trans_le r.hy
  have pw : (1+y*A)^(B.card+D.card) ≤ y^64 := by
    refine (pow_le_pow_left₀ (by positivity) r.multiplier _).trans ?_
    rw [← pow_mul]
    exact pow_le_pow_right₀ r.hy (by omega)
  rw [one_div,← div_eq_inv_mul,div_le_iff₀ (by positivity),mul_comm (2*exp 1)]
  exact w.trans (mul_le_mul pw (mul_le_mul_of_nonneg_left (exp_le_exp.mpr r.tail)
    (by norm_num)) (by positivity) (by positivity))

end Response.Regular
