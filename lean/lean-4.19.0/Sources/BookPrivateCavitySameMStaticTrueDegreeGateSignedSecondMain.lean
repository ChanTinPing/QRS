module

public import BookPrivateCavitySameMStaticTrueDegreeGateSignedZeroSecondAlgebra
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset
open scoped Classical BigOperators
noncomputable section

theorem degree_gate_signed_second_main_from_gram_and_hit {T : Type*}
    (A : Finset T) (k x y z d : T→ℝ)
    (s Ex Ey Exy L H J Jrep K P Q : ℝ) (hJ : 0≤J) (hJrep : 0≤Jrep)
    (hk : ∀ t∈A,0≤k t) (hK : ∑ t∈A,k t≤K)
    (hdiagx : |(∑ t∈A,(x t)^2)-2*s^2|≤Ex)
    (hdiagy : |(∑ t∈A,(y t)^2)-2*s^2|≤Ey)
    (hcross : |∑ t∈A,x t*y t|≤Exy)
    (hlog : |(∑ t∈A,k t*(x t+y t))-2*s|≤L)
    (hhit : |(∑ t∈A,k t*z t)+4*s|≤H)
    (hdenom : ∀ t∈A,|d t-z t|≤Jrep)
    (hchildren : ∑ t∈A,|x t+y t|≤P)
    (hfull : ∑ t∈A,|d t|≤Q)
    (hpoint : ∀ t∈A,|d t|≤J) :
    |(∑ t∈A,(2*k t*(x t+y t+d t)-(x t+y t+d t)^2))+4*s+4*s^2|≤
      2*(L+H+Jrep*K)+(Ex+Ey+2*Exy)+J*(2*P+Q) := by
  let u := fun t=>x t+y t
  have hRep : |(∑ t∈A,k t*d t)-(∑ t∈A,k t*z t)|≤Jrep*K := by
    rw [←sum_sub_distrib]
    simp_rw [←mul_sub]
    have h := degree_gate_signed_product_mixed_bound A (fun t=>d t-z t) k Jrep hdenom
    have hc : ∑ t∈A,|k t|≤K := (sum_congr rfl fun t ht=>abs_of_nonneg (hk t ht)).trans_le hK
    simpa only [mul_comm] using h.trans (mul_le_mul_of_nonneg_left hc hJrep)
  have hSQ₀ := degree_gate_signed_child_square_from_gram A x y s Ex Ey Exy hdiagx hdiagy hcross
  have hSQ₁ := degree_gate_signed_incidence_square_replace A u d J P Q hJ hpoint hchildren hfull
  let W := fun t=>u t+d t
  have hLin : |(∑ t∈A,k t*W t)+2*s|≤L+H+Jrep*K := by
    have hEq : (∑ t∈A,k t*W t)+2*s =
      ((∑ t∈A,k t*u t)-2*s)+((∑ t∈A,k t*z t)+4*s)+
      ((∑ t∈A,k t*d t)-(∑ t∈A,k t*z t)) := by
      simp only [W,mul_add,sum_add_distrib]
      ring
    rw [hEq]
    exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hlog hhit)) hRep)
  have hSQ : |(∑ t∈A,(W t)^2)-4*s^2|≤(Ex+Ey+2*Exy)+J*(2*P+Q) := by
    rw [show (∑ t∈A,(W t)^2)-4*s^2=
      ((∑ t∈A,(u t)^2)-4*s^2)+((∑ t∈A,(W t)^2)-(∑ t∈A,(u t)^2)) by ring]
    exact (abs_add_le _ _).trans (add_le_add hSQ₀ hSQ₁)
  change |(∑ t∈A,(2*k t*W t-(W t)^2))+4*s+4*s^2|≤_
  rw [show (∑ t∈A,(2*k t*W t-(W t)^2))+4*s+4*s^2=
    2*((∑ t∈A,k t*W t)+2*s)-((∑ t∈A,(W t)^2)-4*s^2) by
    simp only [sum_sub_distrib,mul_assoc,←mul_sum]; ring]
  refine (abs_sub _ _).trans (add_le_add (show |2*((∑ t∈A,k t*W t)+2*s)|≤2*(L+H+Jrep*K) from ?_) hSQ) |>.trans_eq (by ring)
  rw [abs_mul,abs_of_nonneg (show (0:ℝ)≤2 by norm_num)]
  exact mul_le_mul_of_nonneg_left hLin (by norm_num)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
