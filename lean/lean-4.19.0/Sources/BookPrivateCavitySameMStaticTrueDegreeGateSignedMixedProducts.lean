module

public import BookPrivateCavitySameMStaticTrueDegreeGateSignedCancellationAlgebra
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Set
open scoped Classical BigOperators
noncomputable section

variable {T : Type*}

theorem degree_gate_signed_product_mixed_bound
    (A : Finset T) (f g : T → ℝ) (P : ℝ) (hP : ∀ t∈A,|f t|≤P) :
    |∑ t∈A,f t*g t|≤P*∑ t∈A,|g t| := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [mul_sum]
  apply sum_le_sum
  intro t ht
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (hP t ht) (abs_nonneg _)

theorem degree_gate_signed_product_substitution (A : Finset T)
    (f F g G : T→ℝ) (ε M₁ M₂ : ℝ)
    (hε : 0≤ε)
    (hF : ∀ t∈A,|f t-F t|≤ε) (hG : ∀ t∈A,|g t-G t|≤ε)
    (hm₁ : ∑ t∈A,|g t|≤M₁) (hm₂ : ∑ t∈A,|F t|≤M₂) :
    |(∑ t∈A,f t*g t)-(∑ t∈A,F t*G t)|≤ε*(M₁+M₂) := by
  have hEq : (∑ t∈A,f t*g t)-(∑ t∈A,F t*G t) =
      (∑ t∈A,(f t-F t)*g t)+(∑ t∈A,(g t-G t)*F t) := by
    rw [←sum_sub_distrib,←sum_add_distrib]
    exact sum_congr rfl (fun t _=>by ring)
  rw [hEq]
  refine (abs_add_le _ _).trans ?_
  have h₁ := degree_gate_signed_product_mixed_bound A (fun t=>f t-F t) g ε hF
  have h₂ := degree_gate_signed_product_mixed_bound A (fun t=>g t-G t) F ε hG
  exact (add_le_add (h₁.trans (mul_le_mul_of_nonneg_left hm₁ hε))
    (h₂.trans (mul_le_mul_of_nonneg_left hm₂ hε))).trans_eq (by ring)

theorem degree_gate_signed_incidence_square_replace (A : Finset T)
    (x y : T→ℝ) (ε P Q : ℝ) (hε : 0≤ε)
    (hY : ∀ t∈A,|y t|≤ε)
    (hX : ∑ t∈A,|x t|≤P)
    (hNum : ∑ t∈A,|y t|≤Q) :
    |(∑ t∈A,(x t+y t)^2)-(∑ t∈A,(x t)^2)|≤ ε*(2*P+Q) := by
  have hEq : (∑ t∈A,(x t+y t)^2)-(∑ t∈A,(x t)^2) =
      ∑ t∈A,y t*(2*x t+y t) := by
    rw [←sum_sub_distrib]
    exact sum_congr rfl (fun t _=>by ring)
  rw [hEq]
  refine (degree_gate_signed_product_mixed_bound A y (fun t=>2*x t+y t) ε hY).trans ?_
  apply mul_le_mul_of_nonneg_left _ hε
  calc
    _ ≤ ∑ t∈A,(2*|x t|+|y t|) := by
      apply sum_le_sum
      intro t _
      exact (abs_add_le _ _).trans_eq (by rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)])
    _ ≤ _ := by rw [sum_add_distrib,←mul_sum]; linarith

theorem degree_gate_signed_curvature_gate_extend (A : Finset T) (F F' : T→ℝ→ℝ)
    (ε σ : ℝ) (hε : 0≤ε)
    (hC : ∀ b∈Set.Icc 0 1,‖∑ t∈A, F' t b‖≤ε)
    (hDer : ∀ b∈Set.Ioo 0 1,HasDerivAt (fun a=>∑ t∈A,F t a) (∑ t∈A,F' t b) b)
    (hCon : ContinuousOn (fun a=>∑ t∈A,F t a) (Set.Icc 0 1))
    (hS : |∑ t∈A,F t 0|≤σ) :
    ∀ b∈Set.Icc 0 1,|∑ t∈A,F t b|≤σ+ε := by
  intro b hb
  by_cases hb0 : b=0
  · subst b
    exact hS.trans (le_add_of_nonneg_right hε)
  have hbpos : 0<b := lt_of_le_of_ne hb.1 (Ne.symm hb0)
  let H : ℝ→ℝ := fun a=>∑ t∈A,F t a
  obtain ⟨x,hx,hxD⟩ := exists_deriv_eq_slope H hbpos
    (hCon.mono (fun _ h=>⟨h.1,h.2.trans hb.2⟩))
    (fun x hx=>(hDer x ⟨hx.1,hx.2.trans_le hb.2⟩).differentiableAt.differentiableWithinAt)
  have hx' : x∈Ioo (0:ℝ) 1 := ⟨hx.1,hx.2.trans_le hb.2⟩
  rw [show deriv H x = ∑ t∈A,F' t x from (hDer x hx').deriv, sub_zero] at hxD
  have hK := hC x ⟨hx'.1.le,hx'.2.le⟩
  rw [Real.norm_eq_abs, hxD, abs_div, abs_of_nonneg hb.1, div_le_iff₀ hbpos] at hK
  have hE := mul_le_mul_of_nonneg_left hb.2 hε
  have hW := abs_add_le (H b-H 0) (H 0)
  rw [sub_add_cancel] at hW
  change |H b|≤σ+ε
  change |H 0|≤σ at hS
  linarith only [hK,hE,hW,hS]

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
