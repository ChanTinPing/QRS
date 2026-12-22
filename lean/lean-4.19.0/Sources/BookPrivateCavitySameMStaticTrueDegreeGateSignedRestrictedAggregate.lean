module

public import BookPrivateCavitySameMStaticTrueDegreeGateSignedMixedProducts
public import BookPrivateCavitySameMStaticTrueDegreeGateSignedCancellationAlgebra
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset
open scoped Classical BigOperators
noncomputable section

theorem degree_gate_signed_child_square_from_gram {T : Type*} (A : Finset T) (x y : T→ℝ)
    (s E₁ E₂ E₃ : ℝ)
    (hx : |(∑ t∈A,(x t)^2)-2*s^2|≤E₁)
    (hy : |(∑ t∈A,(y t)^2)-2*s^2|≤E₂)
    (hxy : |∑ t∈A,x t*y t|≤E₃) :
    |(∑ t∈A,(x t+y t)^2)-4*s^2|≤E₁+E₂+2*E₃ := by
  have hEq : (∑ t∈A,(x t+y t)^2)-4*s^2=
      ((∑ t∈A,(x t)^2)-2*s^2)+((∑ t∈A,(y t)^2)-2*s^2)+2*(∑ t∈A,x t*y t) := by
    rw [show (∑ t∈A,(x t+y t)^2)=(∑ t∈A,((x t)^2+(y t)^2+2*(x t*y t))) from
      sum_congr rfl (fun t _=>by ring)]
    rw [sum_add_distrib,sum_add_distrib,←mul_sum]
    ring
  rw [hEq]
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hx hy)) ?_)
  rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
  exact mul_le_mul_of_nonneg_left hxy (by norm_num)

theorem degree_gate_signed_restricted_child_logs {T : Type*} [DecidableEq T]
    (A : Finset T) (k w₁ w₂ x y : T→ℝ) (b : T) (hb : b∈A) (s E M : ℝ)
    (hK : ∀ t∈A,k t=w₁ t+w₂ t-(if t=b then 2 else 0))
    (h₁₁ : |∑ t∈A,w₁ t*x t|≤E) (h₂₂ : |∑ t∈A,w₂ t*y t|≤E)
    (h₁₂ : |(∑ t∈A,w₁ t*y t)-s|≤E) (h₂₁ : |(∑ t∈A,w₂ t*x t)-s|≤E)
    (hx : |x b|≤M) (hy : |y b|≤M) :
    |(∑ t∈A,k t*(x t+y t))-2*s|≤4*E+4*M := by
  have hEq : (∑ t∈A,k t*(x t+y t))-2*s =
      ((∑ t∈A,w₁ t*x t)+(∑ t∈A,w₂ t*y t))+
      (((∑ t∈A,w₁ t*y t)-s)+((∑ t∈A,w₂ t*x t)-s))-2*(x b+y b) := by
    have hP : (∑ t∈A,k t*(x t+y t))=
        ∑ t∈A,(w₁ t*x t+w₂ t*y t+w₁ t*y t+w₂ t*x t-(if t=b then 2*(x t+y t) else 0)) := by
      apply sum_congr rfl
      intro t ht
      rw [hK t ht]
      split_ifs <;> ring
    rw [hP,sum_sub_distrib,sum_ite_eq',ite_eq_left hb]
    simp only [sum_add_distrib]
    ring
  rw [hEq]
  have hM : |2*(x b+y b)|≤4*M := by
    rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
    exact (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hx hy)) (by norm_num)).trans_eq (by ring)
  exact ((abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add h₁₁ h₂₂))
    ((abs_add_le _ _).trans (add_le_add h₁₂ h₂₁)))) hM)).trans_eq (by ring)

theorem degree_gate_signed_restricted_hit_profile {T : Type*} (A : Finset T)
    (k l y : T→ℝ) (h s ζ J K c₁ c₂ : ℝ) (hh : 0<h) (hs : 0≤s) (hJ : 0≤J)
    (hk : ∀ t∈A,0≤k t) (hK : ∑ t∈A,k t≤K)
    (hExact : (∑ t∈A,k t*l t)=2*(c₁+c₂-2))
    (hc₁ : |c₁/h-1|≤ζ) (hc₂ : |c₂/h-1|≤ζ)
    (hProf : ∀ t∈A,|y t+(s/h)*l t|≤J) :
    |(∑ t∈A,k t*y t)+4*s|≤K*J+4*s*(ζ+1/h) := by
  have hE : (∑ t∈A,k t*y t)+4*s =
        (∑ t∈A,k t*(y t+(s/h)*l t))+(2*s)*(-(c₁/h-1)-(c₂/h-1)+2/h) := by
    have hP : (∑ t∈A,k t*(y t+(s/h)*l t)) =
        (∑ t∈A,k t*y t)+(s/h)*(∑ t∈A,k t*l t) := by
      rw [mul_sum,←sum_add_distrib]
      exact sum_congr rfl (fun t _=>by ring)
    rw [hP,hExact]
    ring
  rw [hE]
  have hT : |∑ t∈A,k t*(y t+(s/h)*l t)|≤K*J := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ t∈A,k t*J := sum_le_sum fun t ht=>by
        rw [abs_mul,abs_of_nonneg (hk t ht)]
        exact mul_le_mul_of_nonneg_left (hProf t ht) (hk t ht)
      _ ≤ _ := by rw [←sum_mul]; exact mul_le_mul_of_nonneg_right hK hJ
  have hR : |-(c₁/h-1)-(c₂/h-1)+2/h|≤2*ζ+2/h := by
    have hA : |-(c₁/h-1)-(c₂/h-1)|≤ζ+ζ :=
      (abs_sub _ _).trans (add_le_add (by simpa only [abs_neg] using hc₁) hc₂)
    have hB : |2/h|≤2/h := le_of_eq (abs_of_nonneg (by positivity))
    exact ((abs_add_le _ _).trans (add_le_add hA hB)).trans_eq (by ring)
  have hF : |(2*s)*(-(c₁/h-1)-(c₂/h-1)+2/h)|≤(2*s)*(2*ζ+2/h) := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0≤2*s)]
    exact mul_le_mul_of_nonneg_left hR (by positivity)
  exact ((abs_add_le _ _).trans (add_le_add hT hF)).trans_eq (by ring)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
