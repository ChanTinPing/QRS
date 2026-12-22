module

public import CriticalQueryTrueResidualForestReferencePoincare
@[expose] public section
namespace JSP960.CriticalQuery.Predictable
open Finset
noncomputable section

variable {C B : Type*} [Fintype C] [Fintype B]

def forestPairBilin (w₀ w₁ w₂ : ℝ) (r v : C→ℝ) (s z : B→ℝ) : ℝ :=
    w₂*((∑ i,r i)*(∑ i,v i)-(∑ i,r i*v i))+
    w₀*((∑ i,s i)*(∑ i,z i)-(∑ i,s i*z i))+
    w₁*((∑ i,r i)*(∑ i,z i)+(∑ i,v i)*(∑ i,s i))

def forestPairLine (b w₁ : ℝ) (r : C→ℝ) (s : B→ℝ) : ℝ :=
  w₁*(∑ i,r i)+b*(∑ i,s i)

theorem forest_finite_sum_sq_card {X : Type*} [Fintype X] (f : X→ℝ) :
    (∑ x,f x)^2≤(Fintype.card X:ℝ)*(∑ x,(f x)^2) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (univ:Finset X) (fun _=>1) f
  simpa [one_mul,one_pow,nsmul_eq_mul] using h

theorem forest_pair_upper_quadratic (w₀ w₁ w₂ : ℝ) (hw₀ : 0≤w₀) (hw₂ : 0≤w₂)
    (hC : 0<(Fintype.card C:ℝ)) (hB : 0<(Fintype.card B:ℝ))
    (r : C→ℝ) (s : B→ℝ) :
    forestPairBilin w₀ w₁ w₂ r r s s≤
      (w₂*(1-(Fintype.card C:ℝ)⁻¹))*(∑ i,r i)^2+
      2*w₁*(∑ i,r i)*(∑ i,s i)+
      (w₀*(1-(Fintype.card B:ℝ)⁻¹))*(∑ i,s i)^2 := by
  have hR : (∑ i,r i)^2/(Fintype.card C:ℝ)≤∑ i,(r i)^2 :=
    (div_le_iff₀ hC).mpr ((forest_finite_sum_sq_card r).trans_eq (mul_comm _ _))
  have hS : (∑ i,s i)^2/(Fintype.card B:ℝ)≤∑ i,(s i)^2 :=
    (div_le_iff₀ hB).mpr ((forest_finite_sum_sq_card s).trans_eq (mul_comm _ _))
  rw [div_eq_mul_inv] at hR hS
  have hR' := mul_le_mul_of_nonneg_left hR hw₂
  have hS' := mul_le_mul_of_nonneg_left hS hw₀
  unfold forestPairBilin
  simp only [←pow_two]
  nlinarith only [hR',hS']

theorem forest_pair_nonpositive_on_line (w₀ w₁ w₂ : ℝ) (hw₀ : 0≤w₀) (hw₂ : 0≤w₂)
    (hC : 0<(Fintype.card C:ℝ)) (hB : 0<(Fintype.card B:ℝ))
    (b : ℝ) (hb : 0<b) (hbe : b=w₀*(1-(Fintype.card B:ℝ)⁻¹))
    (hDet : (w₂*(1-(Fintype.card C:ℝ)⁻¹))*b≤w₁^2)
    (r : C→ℝ) (s : B→ℝ) (hR : forestPairLine b w₁ r s=0) :
    forestPairBilin w₀ w₁ w₂ r r s s≤0 := by
  let A := ∑ i,r i
  let D := ∑ i,s i
  let a := w₂*(1-(Fintype.card C:ℝ)⁻¹)
  have he : D=-(w₁*A)/b := (eq_div_iff hb.ne').mpr (by
    change w₁*A+b*D=0 at hR
    linarith only [hR])
  have h := forest_pair_upper_quadratic w₀ w₁ w₂ hw₀ hw₂ hC hB r s
  rw [←hbe] at h
  change forestPairBilin w₀ w₁ w₂ r r s s≤a*A^2+2*w₁*A*D+b*D^2 at h
  refine h.trans ?_
  rw [he]
  apply (mul_le_mul_iff_left₀ hb).mp
  have hDet' := mul_le_mul_of_nonneg_right hDet (sq_nonneg A)
  change a*b*A^2≤w₁^2*A^2 at hDet'
  calc
    _ = (a*b-w₁^2)*A^2 := by field_simp [hb.ne']; ring
    _ ≤ _ := by linarith only [hDet']

theorem forest_pair_square_shift (ι : Type*) [Fintype ι] (a : ℝ) (f g : ι→ℝ) :
    (∑ i,(f i-a*g i)*(f i-a*g i))=
    (∑ i,f i*f i)-2*a*(∑ i,f i*g i)+a^2*(∑ i,g i*g i) := by
  have hE (i : ι) : (f i-a*g i)*(f i-a*g i)=f i*f i-(2*a)*(f i*g i)+a^2*(g i*g i) := by ring
  simp only [hE,sum_add_distrib,sum_sub_distrib,←mul_sum]

theorem forest_pair_shift (w₀ w₁ w₂ : ℝ) (r v : C→ℝ) (s z : B→ℝ) (a : ℝ) :
    forestPairBilin w₀ w₁ w₂ (fun i=>r i-a*v i) (fun i=>r i-a*v i)
      (fun j=>s j-a*z j) (fun j=>s j-a*z j) =
      forestPairBilin w₀ w₁ w₂ r r s s-2*a*forestPairBilin w₀ w₁ w₂ r v s z+
        a^2*forestPairBilin w₀ w₁ w₂ v v z z := by
  unfold forestPairBilin
  rw [forest_pair_square_shift C a r v,forest_pair_square_shift B a s z]
  simp only [sum_sub_distrib,←mul_sum]
  ring

theorem forest_pair_centered_nonpositive (w₀ w₁ w₂ : ℝ) (hw₀ : 0≤w₀) (hw₂ : 0≤w₂)
    (hC : 0<(Fintype.card C:ℝ)) (hB : 0<(Fintype.card B:ℝ))
    (b : ℝ) (hb : 0<b) (hbe : b=w₀*(1-(Fintype.card B:ℝ)⁻¹))
    (hDet : (w₂*(1-(Fintype.card C:ℝ)⁻¹))*b≤w₁^2)
    (r v : C→ℝ) (s z : B→ℝ)
    (hLine : forestPairLine b w₁ v z≠0)
    (hBase : 0≤forestPairBilin w₀ w₁ w₂ v v z z)
    (hCenter : forestPairBilin w₀ w₁ w₂ r v s z=0) :
    forestPairBilin w₀ w₁ w₂ r r s s≤0 := by
  let a := forestPairLine b w₁ r s/forestPairLine b w₁ v z
  have hE : forestPairLine b w₁ (fun i=>r i-a*v i) (fun i=>s i-a*z i)=0 := by
    have he := div_mul_cancel₀ (forestPairLine b w₁ r s) hLine
    change a*forestPairLine b w₁ v z=forestPairLine b w₁ r s at he
    unfold forestPairLine at he ⊢
    simp only [sum_sub_distrib,←mul_sum]
    nlinarith only [he]
  have h := forest_pair_nonpositive_on_line w₀ w₁ w₂ hw₀ hw₂ hC hB b hb hbe hDet _ _ hE
  rw [forest_pair_shift w₀ w₁ w₂ r v s z a,hCenter,mul_zero,sub_zero] at h
  linarith only [h,mul_nonneg (sq_nonneg a) hBase]

theorem forest_pair_no_real_coordinates (w₀ : ℝ) (hw₀ : 0≤w₀)
    (s : B→ℝ) (hs : ∑ i,s i=0) :
    ((w₀*((∑ i,s i)^2-(∑ i,(s i)^2)))≤0) := by
  rw [hs,zero_pow (by decide : (2:ℕ)≠0)]
  exact mul_nonpos_of_nonneg_of_nonpos hw₀ (sub_nonpos.mpr (sum_nonneg (fun _ _=>sq_nonneg _)))
end
end JSP960.CriticalQuery.Predictable
