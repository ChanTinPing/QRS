module

public import TerminalDegreeLateEnergyThinSameMPrefixScale
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.BookPrivateCavity.SameM
open scoped Classical
noncomputable section

def nativeC4DensityCapacity (n : ℕ) (p : ℝ) : ℝ :=
  (n:ℝ)*((n:ℝ)-1)*((n:ℝ)-2)*((n:ℝ)-3)*p^5/8

theorem c4_density_capacity_Lipschitz (n : ℕ) (hn : 6≤n) (p q ε : ℝ)
    (hp0 : 0≤p) (hq0 : 0≤q)
    (hp : p≤3*(n:ℝ)^(-1/2:ℝ)) (hq : q≤3*(n:ℝ)^(-1/2:ℝ))
    (hε : 0≤ε) (hDiff : |p-q|≤ε/(n:ℝ)) :
    |nativeC4DensityCapacity n p-nativeC4DensityCapacity n q| ≤
      51*ε*(n:ℝ)^(3/2:ℝ) := by
  let x : ℝ := n
  have hx6 : 6≤x := by dsimp [x]; exact_mod_cast hn
  have hx : 0<x := by linarith
  have hx1 : 1≤x := by linarith
  let d := Real.sqrt x
  have hd0 : 0<d := Real.sqrt_pos.mpr hx
  have hd : d^2=x := Real.sq_sqrt hx.le
  have hd1 : 1≤d := (Real.le_sqrt (by norm_num) hx.le).mpr (by simpa using hx1)
  let L := 3*d⁻¹
  have hRoot : x^(-1/2:ℝ)=d⁻¹ := by
    rw [show (-1/2:ℝ)=-(1/2) by ring,Real.rpow_neg hx.le,←Real.sqrt_eq_rpow]
  change p≤3*x^(-1/2:ℝ) at hp
  change q≤3*x^(-1/2:ℝ) at hq
  rw [hRoot] at hp hq
  change p≤L at hp
  change q≤L at hq
  have hL : 0≤L := by positivity
  have hProd : 0≤p^4+p^3*q+p^2*q^2+p*q^3+q^4 := by positivity
  have hPower : |p^5-q^5|≤|p-q| *(5*L^4) := by
    rw [show p^5-q^5=(p-q)*(p^4+p^3*q+p^2*q^2+p*q^3+q^4) by ring,abs_mul,abs_of_nonneg hProd]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    have h1 : p^4≤L^4 := by gcongr
    have h2 : p^3*q≤L^3*L := by gcongr
    have h3 : p^2*q^2≤L^2*L^2 := by gcongr
    have h4 : p*q^3≤L*L^3 := by gcongr
    have h5 : q^4≤L^4 := by gcongr
    nlinarith only [h1,h2,h3,h4,h5]
  let P := x*(x-1)*(x-2)*(x-3)
  have h1 : 0≤x-1 := by linarith
  have h2 : 0≤x-2 := by linarith
  have h3 : 0≤x-3 := by linarith
  have hP0 : 0≤P := by dsimp [P]; positivity
  have hP : P≤x^4 := by
    have H : x*(x-1)*(x-2)*(x-3)≤x*x*x*x := by gcongr <;> linarith
    exact H.trans_eq (by ring)
  change |P*p^5/8-P*q^5/8|≤51*ε*x^(3/2:ℝ)
  rw [←sub_div,←mul_sub,abs_div,abs_of_pos (by norm_num : (0:ℝ)<8),abs_mul,abs_of_nonneg hP0]
  have hMul := mul_le_mul hP hPower (abs_nonneg _) (by positivity)
  have hMul' := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hDiff (show 0≤5*L^4 by positivity))
    (show 0≤x^4 by positivity)
  have hdExp : d^3=x^(3/2:ℝ) := by
    dsimp [d]
    rw [Real.sqrt_eq_rpow,←Real.rpow_natCast,←Real.rpow_mul hx.le]
    norm_num
  calc
    _ ≤ x^4*(ε/x*(5*L^4))/8 := div_le_div_of_nonneg_right (hMul.trans hMul') (by norm_num)
    _ = (405/8:ℝ)*ε*x := by
      dsimp [L]
      rw [←hd]
      field_simp
      ring
    _ ≤ _ := by
      rw [←hdExp,←hd]
      have H : d^2≤d^3 := by rw [pow_succ]; nlinarith only [mul_le_mul_of_nonneg_left hd1 (sq_nonneg d)]
      have H' := mul_le_mul_of_nonneg_right (by norm_num : (405/8:ℝ)≤51) (by positivity : 0≤ε*d^2)
      have H'' := mul_le_mul_of_nonneg_left H (show 0≤51*ε by positivity)
      linarith only [H',H'']

#print axioms c4_density_capacity_Lipschitz
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
