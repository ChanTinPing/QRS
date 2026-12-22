module

public import SATDotNorthTrace
public import SATDotNorthOutward
public import Mathlib.Algebra.BigOperators.Field
@[expose] public section

/-! Exactly the integer endpoint/gradient witness conventions of the
middle-band replay. No IEEE arithmetic, candidate optimizer or numerical
root extraction is in the proof. -/
noncomputable section
namespace Response.SATSign.Middle.NorthFinite
open Set Finset Real

def decodeZ (S a : ℤ) : ℝ := (a:ℝ)/S

theorem sqrt_endpoint_check {Y n y l u : ℤ}
    (hY : 0<Y) (hl : 0≤l) (hu : 0≤u)
    (hlo : l^2≤n^2+y*Y) (hhi : n^2+y*Y≤u^2) :
    decodeZ Y l ≤ √((decodeZ Y n)^2+decodeZ Y y) ∧
    √((decodeZ Y n)^2+decodeZ Y y) ≤ decodeZ Y u := by
  have hY' : (0:ℝ)<Y := by exact_mod_cast hY
  have hl' : (0:ℝ)≤l := by exact_mod_cast hl
  have hu' : (0:ℝ)≤u := by exact_mod_cast hu
  have hlo' : (l:ℝ)^2≤(n:ℝ)^2+(y:ℝ)*Y := by exact_mod_cast hlo
  have hhi' : (n:ℝ)^2+(y:ℝ)*Y≤(u:ℝ)^2 := by exact_mod_cast hhi
  have hLeft : decodeZ Y l ^ 2≤(decodeZ Y n)^2+decodeZ Y y := by
    unfold decodeZ
    have h := div_le_div_of_nonneg_right hlo' (sq_nonneg (Y:ℝ))
    convert h using 1 <;> field_simp [hY'.ne']
  have hRight : (decodeZ Y n)^2+decodeZ Y y≤decodeZ Y u ^ 2 := by
    unfold decodeZ
    have h := div_le_div_of_nonneg_right hhi' (sq_nonneg (Y:ℝ))
    convert h using 1 <;> field_simp [hY'.ne']
  have hZ : 0≤(decodeZ Y n)^2+decodeZ Y y := (sq_nonneg _).trans hLeft
  exact ⟨(le_sqrt (div_nonneg hl' hY'.le) hZ).2 hLeft,
    sqrt_le_iff.mpr ⟨div_nonneg hu' hY'.le,hRight⟩⟩

def slopeNum (G b n m : ℤ) : ℤ := (m-n)*((2*G-3*b)*m-b*n)
def slopeDen (G Y v m : ℤ) : ℤ := 2*v*Y*G*m

theorem decode_slope {G Y v b n m : ℤ} (hG : 0<G) (hY : 0<Y) (hv : 0<v) (hm : 0<m) :
    (slopeNum G b n m:ℝ)/(slopeDen G Y v m:ℝ) =
      (1/(v:ℝ))*lossSlope (1-decodeZ G b) (decodeZ Y m) (decodeZ Y n) := by
  have hG' : (0:ℝ)<G := by exact_mod_cast hG
  have hY' : (0:ℝ)<Y := by exact_mod_cast hY
  have hv' : (0:ℝ)<v := by exact_mod_cast hv
  have hm' : (0:ℝ)<m := by exact_mod_cast hm
  unfold slopeNum slopeDen lossSlope decodeZ
  push_cast
  field_simp [hG'.ne',hY'.ne',hv'.ne',hm'.ne']
  ring

variable {I : Type} [Fintype I]

def intWindow (Y : ℤ) (L U : I→ℤ) : Window I := ⟨fun i=>decodeZ Y (L i), fun i=>decodeZ Y (U i)⟩

def intGradLow (A : I→I→ℤ) (L U p : I→ℤ) (H Y C : ℤ) (i : I) : ℤ :=
  C*((∑ j,A i j*(L j+U j))-(∑ j,|A i j| *(U j-L j)))-H*Y*p i

def intGradHigh (A : I→I→ℤ) (L U p : I→ℤ) (H Y C : ℤ) (i : I) : ℤ :=
  C*((∑ j,A i j*(L j+U j))+(∑ j,|A i j| *(U j-L j)))-H*Y*p i

theorem int_grad_decode {H Y C : ℤ} (hH : 0<H) (hY : 0<Y) (hC : 0<C)
    (A : I→I→ℤ) (L U p : I→ℤ) (i : I) :
    (intWindow Y L U).gradLow (fun j k=>decodeZ H (A j k)) (fun j=>decodeZ C (p j)) i =
      decodeZ (H*Y*C) (intGradLow A L U p H Y C i) ∧
    (intWindow Y L U).gradHigh (fun j k=>decodeZ H (A j k)) (fun j=>decodeZ C (p j)) i =
      decodeZ (H*Y*C) (intGradHigh A L U p H Y C i) := by
  have hH' : (0:ℝ)<H := by exact_mod_cast hH
  have hY' : (0:ℝ)<Y := by exact_mod_cast hY
  have hC' : (0:ℝ)<C := by exact_mod_cast hC
  have e₀ (j : I) : (intWindow Y L U).center j=((L j:ℝ)+U j)/(2*(Y:ℝ)) := by
    unfold Window.center intWindow decodeZ
    field_simp [hY'.ne']
  have e₁ (j : I) : (intWindow Y L U).radius j=((U j:ℝ)-L j)/(2*(Y:ℝ)) := by
    unfold Window.radius intWindow decodeZ
    field_simp [hY'.ne']
  have hs₀ : (∑ j, decodeZ H (A i j)*(intWindow Y L U).center j) =
      (∑ j,(A i j:ℝ)*((L j:ℝ)+U j))/(2*(H:ℝ)*Y) := by
    rw [sum_div]
    apply sum_congr rfl
    intro j _
    rw [e₀]
    unfold decodeZ
    field_simp [hH'.ne',hY'.ne']
  have hs₁ : (∑ j, |decodeZ H (A i j)| *(intWindow Y L U).radius j) =
      (∑ j,|(A i j:ℝ)| *((U j:ℝ)-L j))/(2*(H:ℝ)*Y) := by
    rw [sum_div]
    apply sum_congr rfl
    intro j _
    rw [e₁]
    unfold decodeZ
    rw [abs_div,abs_of_pos hH']
    field_simp [hH'.ne',hY'.ne']
  constructor
  · unfold Window.gradLow grad intGradLow
    rw [hs₀,hs₁]
    unfold decodeZ
    push_cast
    field_simp [hC'.ne',hH'.ne',hY'.ne']
    ring
  · unfold Window.gradHigh grad intGradHigh
    rw [hs₀,hs₁]
    unfold decodeZ
    push_cast
    field_simp [hC'.ne',hH'.ne',hY'.ne']
    ring

#print axioms sqrt_endpoint_check
#print axioms decode_slope
#print axioms int_grad_decode
end Response.SATSign.Middle.NorthFinite
