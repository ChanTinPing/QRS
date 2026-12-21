module

public import TrueFourCycleIndependentOffThickPhysicalSquareScale
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Real Finset Filter JSP960.TrueFourCycle
open scoped Classical BigOperators Topology
noncomputable section

/-- Explicit thick normalization with H=√h and d=√N H. The
dimension-sensitive compressed row bound keeps the h^{-1/4} gain. -/
theorem off_thick_gram_scalar_scale
    (N H U M r : ℝ) (hN : 1≤N) (hH : 1≤H) (hU : 1≤U) (hM : 0≤M)
    (hr : 0≤r) (hrH : r*H≤1) (hM' : M≤2*N*(√N*H)) :
    let d := √N*H
    r^3*(√(M*(24*d+2*d*(U*H))*(N*((24*d)^2+N*(U*H)^2)))+
      M*(4*(2*(24*d)+4^2)))≤1000*N^2*U^2/√H := by
  intro d
  have hd1 : 1≤d := one_le_mul_of_one_le_of_one_le (Real.one_le_sqrt.mpr hN) hH
  have hN0 : 0<N := zero_lt_one.trans_le hN
  have hH0 : 0<H := zero_lt_one.trans_le hH
  have hU0 : 0<U := zero_lt_one.trans_le hU
  have hd : 0≤d := zero_le_one.trans hd1
  have hd2 : d^2=N*H^2 := by unfold d; rw [mul_pow,Real.sq_sqrt hN0.le]
  have hU2 : 1≤U^2 := one_le_pow₀ hU
  have hC : 24*d+2*d*(U*H)≤26*d*U*H := by
    have hm := mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le hU hH) (show 0≤24*d by positivity)
    nlinarith only [hm]
  have hF : N*((24*d)^2+N*(U*H)^2)≤577*N^2*U^2*H^2 := by
    rw [mul_pow 24 d,hd2,mul_pow U H]
    have h := mul_le_mul_of_nonneg_left hU2 (show 0≤576*N^2*H^2 by positivity)
    nlinarith only [h]
  have hS : M*(24*d+2*d*(U*H))*(N*((24*d)^2+N*(U*H)^2))≤
      (174*N^2*U^2*H^2*√H)^2 := by
    calc
      _ ≤ (2*N*d)*(26*d*U*H)*(577*N^2*U^2*H^2) := by
        exact mul_le_mul (mul_le_mul hM' hC (by positivity) (by positivity)) hF (by positivity) (by positivity)
      _ = 30004*N^3*U^3*H^3*d^2 := by ring
      _ = 30004*N^4*U^3*H^5 := by rw [hd2]; ring
      _ ≤ _ := by
        have hU4 : U^3≤U^4 := pow_le_pow_right₀ hU (by norm_num)
        -- The actual product is N^3 d², hence N^4, after simplification.
        have hCalc : (174*N^2*U^2*H^2*√H)^2=30276*N^4*U^4*H^5 := by
          rw [mul_pow,Real.sq_sqrt hH0.le]; ring
        rw [hCalc]
        gcongr
        norm_num
  have hS' : √(M*(24*d+2*d*(U*H))*(N*((24*d)^2+N*(U*H)^2)))≤174*N^2*U^2*H^2*√H :=
    (Real.sqrt_le_iff).mpr ⟨by positivity,hS⟩
  have hR : M*(4*(2*(24*d)+4^2))≤512*N^2*H^2 := by
    calc
      _ ≤ (2*N*d)*(256*d) := by
        apply mul_le_mul hM' _ (by positivity) (by positivity)
        nlinarith only [hd1]
      _ = 512*N*d^2 := by ring
      _ = _ := by rw [hd2]; ring
  have hR' : 512*N^2*H^2≤512*N^2*U^2*H^2*√H := by
    have hOne := mul_le_mul_of_nonneg_left
      (one_le_mul_of_one_le_of_one_le hU2 (Real.one_le_sqrt.mpr hH))
      (show 0≤512*N^2*H^2 by positivity)
    nlinarith only [hOne]
  have h3 : r^3≤(H⁻¹)^3 := pow_le_pow_left₀ hr
    ((le_div_iff₀ hH0).mpr hrH |> fun h=>by simpa only [one_div] using h) 3
  calc
    _ ≤ (H⁻¹)^3*((174*N^2*U^2*H^2*√H)+(512*N^2*U^2*H^2*√H)) := by
      exact mul_le_mul h3 (add_le_add hS' (hR.trans hR')) (by positivity) (by positivity)
    _ = 686*N^2*U^2/√H := by
      field_simp [hH0.ne',(Real.sqrt_pos.2 hH0).ne']
      rw [add_mul,mul_assoc _ (√H) (√H),mul_assoc _ (√H) (√H),Real.mul_self_sqrt hH0.le]
      ring
    _ ≤ _ := by gcongr; norm_num

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
