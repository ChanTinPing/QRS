module

public import TrueFourCycleIndependentOffFreshGridWidthPayment
@[expose] public section

namespace JSP960.TrueFourCycle
open Real Finset JSP960.BookPrivateCavity.SameM.DegreeEnergy
open scoped Classical
noncomputable section

/-- Strip precisely the physical factors from the signed gradient
pairing: the genuine triangle count removes N·d·h and the homogeneous
root q pays sqrt(N)·p. The resulting grid loads are h^(-3/2) and h^(-1). -/
theorem off_fresh_physical_pairing_rate
    (N p h d Q ζg ζc K A c T G σ : ℝ)
    (hN : 0<N) (hp : 0<p) (hh : 0<h) (hd : 0<d)
    (hK : 0≤K) (hA : 0≤A) (hc : 0<c)
    (hζg : 0≤ζg) (hζc : 0≤ζc) (hQ : 0≤Q)
    (hT : c*(N*d*h)≤T) (hG : 0≤G) (hσ : 0≤σ)
    (hRoot : √N*Q*p≤1)
    (hGrad : G≤√N*ζg) (hPaid : σ≤A*(N*d)*Q*p*(1+h*ζc))
    (hWidthG : ζg≤K/√h) (hWidthC : ζc≤K/√h) :
    G*σ/T≤(A/c)*(K/(h*√h)+K^2/h) := by
  have ht : 0<T := (mul_pos hc (mul_pos (mul_pos hN hd) hh)).trans_le hT
  have hS : 0<√h := Real.sqrt_pos.mpr hh
  have hS' : (√h)^2=h := Real.sq_sqrt hh.le
  have hA₀ : 0≤A/c := div_nonneg hA hc.le
  have hC₀ : 0≤K/√h := div_nonneg hK hS.le
  have hB : 0≤(ζg/h)+ζg*ζc := by positivity
  calc
    _ ≤ (√N*ζg)*(A*(N*d)*Q*p*(1+h*ζc))/T :=
      div_le_div_of_nonneg_right (mul_le_mul hGrad hPaid hσ (hG.trans hGrad)) ht.le
    _ ≤ (√N*ζg)*(A*(N*d)*Q*p*(1+h*ζc))/(c*(N*d*h)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hT
    _ = (A/c)*(√N*Q*p)*(ζg/h+ζg*ζc) := by
      field_simp [hc.ne',hN.ne',hd.ne',hh.ne']; ring
    _ ≤ (A/c)*(1:ℝ)*(ζg/h+ζg*ζc) := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hRoot hA₀) hB
    _ ≤ (A/c)*((K/√h)/h+(K/√h)*(K/√h)) := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (add_le_add
        (div_le_div_of_nonneg_right hWidthG hh.le)
        (mul_le_mul hWidthG hWidthC hζc hC₀)) hA₀
    _ = _ := by
      congr 1
      rw [show (K/√h)*(K/√h)=K^2/h by rw [←mul_div_mul_comm,←pow_two,←pow_two,hS']]
      field_simp [hh.ne',hS.ne']; ring

#print axioms off_fresh_physical_pairing_rate
end
end JSP960.TrueFourCycle
