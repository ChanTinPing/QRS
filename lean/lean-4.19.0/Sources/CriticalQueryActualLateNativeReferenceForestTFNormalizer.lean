module

public import CriticalQueryActualLateNativeReferenceCycleSurvivalNumeric
public import CriticalQueryReferenceVetoSparseNumeric
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset SimpleGraph Predictable Poissonization Reference
open scoped Classical
noncomputable section

theorem reference_triangle_intensity_calibration (r : ℕ) (hr : 3≤r) (q : ℝ)
    (hq : 0≤q) (hc : (r:ℝ)*q≤1) :
    ((r:ℝ)*q)^3/6-1/(2*(r:ℝ))≤(r.choose 3:ℝ)*q^3 := by
  let R : ℝ := r
  have hR : 0<R := by unfold R; exact_mod_cast (show 0<r by omega)
  have hNat : (r-2)*(r-1)*r=6*r.choose 3 := by
    have h := Nat.descFactorial_eq_factorial_mul_choose r 3
    simpa [Nat.descFactorial_succ,Nat.factorial_succ,mul_assoc] using h
  have hReal : (((r-2:ℕ):ℝ))*(((r-1:ℕ):ℝ))*R=6*(r.choose 3:ℝ) := by
    unfold R
    exact_mod_cast hNat
  rw [Nat.cast_sub (by omega : 2≤r),Nat.cast_sub (by omega : 1≤r)] at hReal
  have hd : R^3/6-(r.choose 3:ℝ)≤R^2/2 := by
    have h : (R-2)*(R-1)*R=6*(r.choose 3:ℝ) := by simpa only [R,Nat.cast_ofNat,Nat.cast_one] using hReal
    nlinarith only [h,hR.le]
  have hc3 : R^3*q^3≤1 := by rw [←mul_pow]; exact pow_le_one₀ (by positivity) hc
  have hB : R^2/2*q^3≤1/(2*R) := by
    apply (le_div_iff₀ (by positivity : 0<2*R)).mpr
    nlinarith only [hc3]
  rw [mul_pow]
  have h := mul_le_mul_of_nonneg_right hd (pow_nonneg hq 3)
  linarith only [h,hB]

theorem reference_TF_normalizer_exp_upper
    (r : ℕ) (hr : 3≤r) (q : ℝ) (hq : 0≤q) (h1 : q<1) (hc : (r:ℝ)*q≤1) :
    let c := (r:ℝ)*q
    let e := (1/2+Real.exp (1/6))/(r:ℝ)
    eventProb (bitField (E:=Finset (Fin r)) q hq h1.le)
      (erTriangleFree (univ : Finset (Fin r)))≤Real.exp (-c^3/6+e) := by
  intro c e
  let R : ℝ := r
  let p := (1-q^3)^r.choose 3
  let T := eventProb (bitField (E:=Finset (Fin r)) q hq h1.le) (erTriangleFree univ)
  let E := (r.choose 3:ℝ)*(3*R)*(q^5+q^6)
  have hR : 0<R := by unfold R; exact_mod_cast (show 0<r by omega)
  have hq2 : q≤1/2 := by
    have hn : 2≤R := by unfold R; exact_mod_cast (show 2≤r by omega)
    have h := mul_le_mul_of_nonneg_right hn hq
    linarith only [h,hc]
  have hq3 : q^3≤1/2 := by
    have h := pow_le_pow_left₀ hq hq2 3
    norm_num at h
    linarith only [h]
  have hErr : E≤1/R := by
    have h := (er_veto_sparse_scalars r 0 q 1 (by omega) hq h1.le hq3 hc).2.1
    simpa only [one_pow] using h
  have hApprox : T≤p+E := by
    have h := er_triangle_free_product_approx (univ : Finset (Fin r)) q hq h1.le
    rw [card_univ,Fintype.card_fin] at h
    have he := (le_abs_self _).trans h
    change T-p≤E at he
    linarith only [he]
  have hp : p≤Real.exp (-(r.choose 3:ℝ)*q^3) := by
    unfold p
    rw [show -(r.choose 3:ℝ)*q^3=(r.choose 3:ℝ)*(-q^3) by ring,Real.exp_natCast_mul]
    have h : 1-q^3≤Real.exp (-q^3) := by linarith only [Real.add_one_le_exp (-q^3)]
    exact pow_le_pow_left₀ (by linarith) h _
  have hCal := reference_triangle_intensity_calibration r hr q hq hc
  change c^3/6-1/(2*R)≤(r.choose 3:ℝ)*q^3 at hCal
  have hp' := hp.trans (Real.exp_le_exp.mpr (show -(r.choose 3:ℝ)*q^3≤-c^3/6+1/(2*R) by linarith only [hCal]))
  have hC : 0≤c := by unfold c; positivity
  have hC3 : c^3≤1 := pow_le_one₀ hC hc
  let a := 1/(2*R)
  let b := Real.exp (1/6)/R
  have ha : 0≤a := by unfold a; positivity
  have hb : 0≤b := by unfold b; positivity
  have hb' : Real.exp (c^3/6)/R≤b :=
    div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by linarith only [hC3])) hR.le
  have hInner : Real.exp a+Real.exp (c^3/6)/R≤Real.exp (a+b) := by
    rw [Real.exp_add]
    have h1 : 1≤Real.exp a := Real.one_le_exp ha
    have h2 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp b) (Real.exp_pos a).le
    have h3 := mul_le_mul_of_nonneg_right h1 hb
    linarith only [h2,h3,hb']
  have he : a+b=e := by unfold a b e R; ring
  change T≤_
  calc
    T≤Real.exp (-c^3/6+a)+1/R := hApprox.trans (add_le_add hp' hErr)
    _=Real.exp (-c^3/6)*(Real.exp a+Real.exp (c^3/6)/R) := by
      rw [Real.exp_add,mul_add]
      congr 1
      rw [←mul_div_assoc,←Real.exp_add,show -c^3/6+c^3/6=0 by ring,Real.exp_zero]
    _≤Real.exp (-c^3/6)*Real.exp (a+b) := mul_le_mul_of_nonneg_left hInner (Real.exp_pos _).le
    _=Real.exp (-c^3/6+e) := by rw [←Real.exp_add,he]

#print axioms reference_TF_normalizer_exp_upper
end
end JSP960.CriticalQuery.FixedSample
