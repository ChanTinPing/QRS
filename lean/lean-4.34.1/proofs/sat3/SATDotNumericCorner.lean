module

public import SATDotNumericPoly
@[expose] public section

/-! Exact rational accounting for a mixed report rectangle. Positive
mass prices take a chord, while negative prices take their tangent.
Only the cross-products local to this rectangle enter the checker. -/
noncomputable section
namespace Response.SATSign.DotMoment.NumericAxis
open Finset

def massAt (a m p : ℝ) := if 0≤a then a*p^2 else a*m*(2*p-m)
def massUpper (C a m p : ℤ) : ℤ :=
  if 0≤a then ceilDiv (a*p^2*U) (10^10*C^2)
  else ceilDiv (a*m*(4*p-m)*U) (10^10*4*C^2)

def cornerOK (C : ℤ) (s t : ℕ) (a b e m x p d ℓ g : ℤ) : Prop :=
  p^s*x^t*U ≤
    (d+(ℓ*(p-x))/C+1000*e+(2*b*g)/(10^10*U)-massUpper C a m p)*C^(s+t)

theorem massUpper_sound {C a m p : ℤ} (hC : 0<C) :
    massAt ((a:ℝ)/10^10) ((m:ℝ)/(2*(C:ℝ))) (coord C p) ≤ (massUpper C a m p:ℝ)/10^12 := by
  have hC' : 0<(C:ℝ) := by exact_mod_cast hC
  have hsign : (0:ℝ)≤(a:ℝ)/10^10 ↔ 0≤a := by
    constructor
    · intro h
      have hh := (le_div_iff₀ (by norm_num : (0:ℝ)<10^10)).mp h
      exact_mod_cast (show (0:ℝ)≤(a:ℝ) by linarith only [hh])
    · intro h
      apply div_nonneg _ (by norm_num)
      exact_mod_cast h
  unfold massAt massUpper
  by_cases h : 0≤a
  · simp only [hsign.mpr h,h,ite_true]
    have hd : 0<10^10*C^2 := by positivity
    have H := div_le_ceil (a*p^2*U) hd
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<10^12)).mpr
    convert H using 1
    unfold coord
    norm_num [U]
    field_simp [hC'.ne']
  · simp only [show ¬ (0:ℝ)≤(a:ℝ)/10^10 from fun hx => h (hsign.mp hx),h,ite_false]
    have hd : 0<10^10*4*C^2 := by positivity
    have H := div_le_ceil (a*m*(4*p-m)*U) hd
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<10^12)).mpr
    convert H using 1
    unfold coord
    norm_num [U]
    field_simp [hC'.ne']
    ring

theorem corner_sound {C : ℤ} {s t : ℕ} {a b e m x p d ℓ g : ℤ}
    (hC : 0<C) (hc : cornerOK C s t a b e m x p d ℓ g) :
    (coord C p)^s*(coord C x)^t+
        massAt ((a:ℝ)/10^10) ((m:ℝ)/(2*(C:ℝ))) (coord C p) -
        2*((b:ℝ)/10^10)*((g:ℝ)/10^24) ≤
      (d:ℝ)/10^12+((ℓ:ℝ)/10^12)*(coord C p-coord C x)+(e:ℝ)/10^9 := by
  let L := (ℓ*(p-x))/C
  let G := (2*b*g)/(10^10*U)
  let A := massUpper C a m p
  have hC' : 0<(C:ℝ) := by exact_mod_cast hC
  have hc' : (p:ℝ)^s*(x:ℝ)^t*(U:ℝ) ≤
      ((d:ℝ)+(L:ℝ)+1000*(e:ℝ)+(G:ℝ)-(A:ℝ))*(C:ℝ)^(s+t) := by exact_mod_cast hc
  have hL : (L:ℝ) ≤ (ℓ:ℝ)*((p:ℝ)-(x:ℝ))/(C:ℝ) := by
    simpa only [L,Int.cast_mul,Int.cast_sub] using floor_le_div (ℓ*(p-x)) hC
  have hG : (G:ℝ) ≤ 2*(b:ℝ)*(g:ℝ)/(10^10*(U:ℝ)) := by
    have ht := floor_le_div (2*b*g) (show 0<10^10*U by decide)
    simpa only [G,Int.cast_mul,Int.cast_pow,Int.cast_ofNat] using ht
  have hA := massUpper_sound (a:=a) (m:=m) (p:=p) hC
  have hP : (coord C p)^s*(coord C x)^t * (U:ℝ) ≤
      (d:ℝ)+(L:ℝ)+1000*(e:ℝ)+(G:ℝ)-(A:ℝ) := by
    unfold coord
    rw [div_pow,div_pow,div_mul_div_comm,←pow_add]
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ (pow_pos hC' _)).mpr hc'
  have hE : (ℓ:ℝ)*((p:ℝ)-(x:ℝ))/(C:ℝ) =
      (ℓ:ℝ)*(coord C p-coord C x) := by unfold coord; rw [← sub_div]; ring
  rw [hE] at hL
  norm_num [U] at hP hG
  linarith only [hP,hG,hL,hA]

#print axioms massUpper_sound
#print axioms corner_sound
end Response.SATSign.DotMoment.NumericAxis

