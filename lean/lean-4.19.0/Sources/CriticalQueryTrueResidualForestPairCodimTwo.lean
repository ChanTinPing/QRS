module

public import CriticalQueryTrueResidualForestGroupBilinear
@[expose] public section
namespace JSP960.CriticalQuery.Predictable
open Finset
open scoped Classical
noncomputable section
variable {R B C : Type*} [Fintype R] [Fintype B] [Fintype C] [DecidableEq C] [DecidableEq B]

theorem forest_two_block_centered_nonpositive
    (κ : R→C) (m s : ℕ) (hS : s+2≤m) (hC : Fintype.card C≤m-s)
    (hB : Fintype.card B=s+2) (u : ℝ) (hu : 0<u) (f : R⊕B→ℝ)
    (hMean : (∑ x,∑ y,forestTwoBlockPairWeight κ
      (forestPolarizedCoefficient m s u) (forestPolarizedCoefficient m (s+1) u)
      (forestPolarizedCoefficient m (s+2) u) x y*f x)=0) :
    (∑ x,∑ y,forestTwoBlockPairWeight κ
      (forestPolarizedCoefficient m s u) (forestPolarizedCoefficient m (s+1) u)
      (forestPolarizedCoefficient m (s+2) u) x y*f x*f y)≤0 := by
  let w₀ := forestPolarizedCoefficient m s u
  let w₁ := forestPolarizedCoefficient m (s+1) u
  let w₂ := forestPolarizedCoefficient m (s+2) u
  let r := forestLinkGroupSum κ (f∘Sum.inl)
  let v := forestLinkGroupSum κ (fun _=>1)
  let t := f∘Sum.inr
  let z : B→ℝ := fun _=>1
  let b := w₀*(1-(Fintype.card B:ℝ)⁻¹)
  have hw₀ : 0<w₀ := div_pos (pow_pos hu _)
    (by exact_mod_cast Nat.choose_pos (show s≤m by omega))
  have hw₁ : 0<w₁ := div_pos (pow_pos hu _)
    (by exact_mod_cast Nat.choose_pos (show s+1≤m by omega))
  have hw₂ : 0<w₂ := div_pos (pow_pos hu _)
    (by exact_mod_cast Nat.choose_pos hS)
  have hB' : (Fintype.card B:ℝ)=(s:ℝ)+2 := by exact_mod_cast hB
  have hB₁ : 1<(Fintype.card B:ℝ) := by rw [hB']; linarith [Nat.cast_nonneg (α:=ℝ) s]
  have hb : 0<b := mul_pos hw₀ (sub_pos.mpr (inv_lt_one_of_one_lt₀ hB₁))
  have hMC : forestPairBilin w₀ w₁ w₂ r v t z=0 := by
    have h := forest_two_block_group_bilinear κ w₀ w₁ w₂ f (fun _=>1)
    change _=forestPairBilin w₀ w₁ w₂ r v t z at h
    rw [←h]
    simpa only [mul_one] using hMean
  change (∑ x,∑ y,forestTwoBlockPairWeight κ w₀ w₁ w₂ x y*f x*f y)≤0
  rw [forest_two_block_group_bilinear]
  change forestPairBilin w₀ w₁ w₂ r r t t≤0
  by_cases hc : Fintype.card C=0
  · have hI : IsEmpty C := Fintype.card_eq_zero_iff.mp hc
    have hM : w₀*((Fintype.card B:ℝ)-1)*(∑ x,t x)=0 := by
      unfold forestPairBilin at hMC
      simp only [Finset.sum_of_isEmpty,zero_mul,sub_self,zero_sub,mul_zero,add_zero,zero_add] at hMC
      unfold z at hMC
      simp only [sum_const,nsmul_eq_mul,mul_one,card_univ] at hMC
      linarith only [hMC]
    have h0 : ∑ x,t x=0 := (mul_eq_zero.mp hM).resolve_left (mul_pos hw₀ (sub_pos.mpr hB₁)).ne'
    unfold forestPairBilin
    simp only [Finset.sum_of_isEmpty,zero_mul,sub_self,zero_sub,mul_zero,add_zero,zero_add,←pow_two]
    simpa only [zero_pow (by decide : (2:ℕ)≠0),sub_self,mul_zero,zero_add]
      using forest_pair_no_real_coordinates w₀ hw₀.le t h0
  · have hC0 : 0<(Fintype.card C:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hc
    have hD := forest_polarized_link_determinant_nonpos m s (Fintype.card C) hS
      (Nat.pos_of_ne_zero hc) hC u hu
    have hD' : (w₂*(1-(Fintype.card C:ℝ)⁻¹))*b≤w₁^2 := by
      unfold b w₀ w₁ w₂
      rw [hB']
      simpa only [mul_comm (forestPolarizedCoefficient m (s+2) u) _,
        mul_comm (forestPolarizedCoefficient m s u) _] using hD
    have hL : forestPairLine b w₁ v z≠0 := by
      apply ne_of_gt
      unfold forestPairLine z v forestLinkGroupSum
      have hV : 0≤∑ i : C,∑ j : R,if κ j=i then (1:ℝ) else 0 :=
        sum_nonneg (fun i _=>sum_nonneg (fun j _=>by split_ifs <;> norm_num))
      have hsum : 0<∑ _i : B,(1:ℝ) := by
        simp only [sum_const,nsmul_eq_mul,mul_one]
        exact zero_lt_one.trans hB₁
      exact add_pos_of_nonneg_of_pos (mul_nonneg hw₁.le hV) (mul_pos hb hsum)
    have hBase : 0≤forestPairBilin w₀ w₁ w₂ v v z z := by
      have h := forest_two_block_group_bilinear κ w₀ w₁ w₂ (fun _ : R⊕B=>(1:ℝ)) (fun _ : R⊕B=>1)
      change _ = forestPairBilin w₀ w₁ w₂ v v z z at h
      rw [←h]
      refine sum_nonneg (fun x _=>sum_nonneg (fun y _=>?_))
      simp only [mul_one]
      cases x <;> cases y <;> simp [forestTwoBlockPairWeight,hw₀.le,hw₁.le,hw₂.le]
      all_goals split_ifs <;> first | exact hw₀.le | exact hw₂.le | exact le_rfl
    exact forest_pair_centered_nonpositive w₀ w₁ w₂ hw₀.le hw₂.le hC0
      (zero_lt_one.trans hB₁) b hb rfl hD' r v t z hL hBase hMC

end
end JSP960.CriticalQuery.Predictable
