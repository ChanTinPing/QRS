module

-- Unverified source: absolute correction for opposite repeats and diagonal overlaps.
public import TrueFourCycleIndependentTwoSidedTrace
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset Matrix JSP960.BookPrivateCavity.SameM
open scoped BigOperators
noncomputable section
variable {I : Type*} [Fintype I]

theorem two_side_abs_sq_delta {x e q δ : ℝ}
    (hx : |x|≤q) (he : |e|≤δ) :
    |(x+e)^2-x^2|≤(2*q+δ)*|e| := by
  rw [show (x+e)^2-x^2=(2*x+e)*e by ring,abs_mul]
  refine mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans ?_) (abs_nonneg _)
  rw [abs_mul,abs_of_nonneg (show (0:ℝ)≤2 by norm_num)]
  exact add_le_add (mul_le_mul_of_nonneg_left hx (by norm_num)) he

theorem two_side_abs_pow_four_delta {x e q δ : ℝ}
    (hq : 0≤q) (hδ : 0≤δ) (hx : |x|≤q) (he : |e|≤δ) :
    |(x+e)^4-x^4|≤4*(q+δ)^3*|e| := by
  let y := x+e
  have hy : |y|≤q+δ := (abs_add_le _ _).trans (add_le_add hx he)
  have hx' : |x|≤q+δ := hx.trans (le_add_of_nonneg_right hδ)
  have hp := add_nonneg hq hδ
  have hS : |y+x|≤2*(q+δ) := (abs_add_le _ _).trans ((add_le_add hy hx').trans_eq (by ring))
  have hS₂ : |y^2+x^2|≤2*(q+δ)^2 := by
    rw [abs_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))]
    have h₁ := pow_le_pow_left₀ (abs_nonneg _) hy 2
    have h₂ := pow_le_pow_left₀ (abs_nonneg _) hx' 2
    rw [sq_abs] at h₁ h₂
    linarith only [h₁,h₂]
  change |y^4-x^4|≤_
  rw [show y^4-x^4=(y+x)*(y^2+x^2)*e by unfold y; ring,abs_mul,abs_mul]
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul hS hS₂ (abs_nonneg _) (mul_nonneg (by norm_num) hp)) (abs_nonneg _)).trans_eq (by ring)

theorem two_side_repeat_row_delta (B E : Matrix I I ℝ)
    {q δ a R : ℝ} (hq : 0≤q) (hδ : 0≤δ) (ha : 0≤a) (hR : 0≤R)
    (hBq : ∀ i j,|B i j|≤q) (hEδ : ∀ i j,|E i j|≤δ)
    (hBa : ∀ i,∑ j,(B i j)^2≤a) (hER : ∀ i,twoSideRowMass E i≤R) :
    |(∑ i,(∑ j,((B+E) i j)^2)^2)-(∑ i,(∑ j,(B i j)^2)^2)|≤
      (2*a+(2*q+δ)*R)*(2*q+δ)*twoSideTotalMass E := by
  let X (i : I) := ∑ j,((B+E) i j)^2
  let Y (i : I) := ∑ j,(B i j)^2
  let K := 2*q+δ
  have hK : 0≤K := by unfold K; positivity
  have hD (i : I) : |X i-Y i|≤K*twoSideRowMass E i := by
    unfold X Y twoSideRowMass
    rw [←Finset.sum_sub_distrib,Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    exact Finset.sum_le_sum (fun j _=>two_side_abs_sq_delta (hBq i j) (hEδ i j))
  have hS (i : I) : |X i+Y i|≤2*a+K*R := by
    have hX : 0≤X i := Finset.sum_nonneg (fun _ _=>sq_nonneg _)
    have hY : 0≤Y i := Finset.sum_nonneg (fun _ _=>sq_nonneg _)
    rw [abs_of_nonneg (add_nonneg hX hY)]
    have A := (le_abs_self (X i-Y i)).trans ((hD i).trans (mul_le_mul_of_nonneg_left (hER i) hK))
    have B := hBa i
    linarith only [A,B]
  change |(∑ i,(X i)^2)-(∑ i,(Y i)^2)|≤(2*a+K*R)*K*twoSideTotalMass E
  rw [←Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  unfold twoSideTotalMass
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [show X i^2-Y i^2=(X i+Y i)*(X i-Y i) by ring,abs_mul]
  exact (mul_le_mul (hS i) (hD i) (abs_nonneg _)
    (by positivity : 0≤2*a+K*R)).trans_eq (by ring)

theorem two_side_fourth_entry_delta (B E : Matrix I I ℝ) {q δ : ℝ}
    (hq : 0≤q) (hδ : 0≤δ)
    (hBq : ∀ i j,|B i j|≤q) (hEδ : ∀ i j,|E i j|≤δ) :
    |(∑ i,∑ j,((B+E) i j)^4)-(∑ i,∑ j,(B i j)^4)|≤
      4*(q+δ)^3*twoSideTotalMass E := by
  rw [←Finset.sum_sub_distrib]
  have h (i : I) : |(∑ j,((B+E) i j)^4)-(∑ j,(B i j)^4)|≤
      4*(q+δ)^3*twoSideRowMass E i := by
    unfold twoSideRowMass
    rw [←Finset.sum_sub_distrib,Finset.mul_sum]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum (fun j _=>two_side_abs_pow_four_delta hq hδ (hBq i j) (hEδ i j)))
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  unfold twoSideTotalMass
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun i _=>h i)

#print axioms two_side_repeat_row_delta
#print axioms two_side_fourth_entry_delta
end
end JSP960.TrueFourCycle
