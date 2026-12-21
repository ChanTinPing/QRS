module

public import Response.SATSign.FaceSeries
@[expose] public section

namespace Response.SATSign

def armScale (M a b : ℤ) : ℤ := M*(a+b)-a*b

def armNumerators (M a b : ℤ) : ℤ × ℤ × ℤ :=
  ((M-a)*b,(M-b)*a,a*b)

theorem armNumerators_sum (M a b : ℤ) :
    (armNumerators M a b).1+(armNumerators M a b).2.1+(armNumerators M a b).2.2 =
      armScale M a b := by unfold armNumerators armScale; dsimp; ring

theorem floorArmParameter {D w n : ℤ} (hD : 0<D) (hw : 0<w) (hn : 0≤n) (hnw : n≤w) :
    |(n:ℝ)/(w:ℝ)|≤1 ∧
    |((D*n/w:ℤ):ℝ)/(D:ℝ)|≤1 ∧
    |((D*n/w:ℤ):ℝ)/(D:ℝ)-(n:ℝ)/(w:ℝ)|≤1/(D:ℝ) := by
  have hDr : 0<(D:ℝ) := by positivity
  have hwr : 0<(w:ℝ) := by positivity
  have hnr : 0≤(n:ℝ) := by positivity
  have hnrw : (n:ℝ)≤(w:ℝ) := by exact_mod_cast hnw
  have h₁ := floor_le_div (D*n) hw
  have h₂ := div_sub_one_lt_floor (D*n) hw
  have hC : (((D*n:ℤ):ℝ)/(w:ℝ))/(D:ℝ)=(n:ℝ)/(w:ℝ) := by push_cast; field_simp
  have hL := div_le_div_of_nonneg_right h₁ hDr.le
  have hU := div_lt_div_of_pos_right h₂ hDr
  rw [hC] at hL
  rw [sub_div,hC] at hU
  have hN : 0≤((D*n/w:ℤ):ℝ)/(D:ℝ) := by
    have h : 0≤D*n/w := Int.ediv_nonneg (mul_nonneg hD.le hn) hw.le
    positivity
  have hT : (n:ℝ)/(w:ℝ)≤1 := (div_le_one hwr).2 hnrw
  refine ⟨?_,?_,abs_le.2 ⟨by linarith,by linarith⟩⟩
  · simpa only [abs_of_nonneg (by positivity : (0:ℝ)≤(n:ℝ)/(w:ℝ))] using hT
  · simpa only [abs_of_nonneg hN] using hL.trans hT

theorem negParameter {p q : ℝ} {δ : ℝ}
    (h : |p|≤1 ∧ |q|≤1 ∧ |q-p|≤δ) :
    |-p|≤1 ∧ |-q|≤1 ∧ |-q- -p|≤δ := by
  rw [abs_neg,abs_neg,show -q- -p=-(q-p) by ring,abs_neg]
  exact h

/-- Apply the wide row certificate to the literal three signed grid
parameters from an ordered pair of positive survival atoms. -/
theorem twoArmWideCoeff (M a b : ℤ) (hA : 0<a) (hB : 0<b) (ha : a≤M) (hb : b≤M)
    (plus inner : Bool) (N i j : ℕ) (hi : i≤98) (hj : j≤98) (hN : j<N) :
    let D := (2:ℤ)^384
    let w := armScale M a b
    let (U,V,C) := armNumerators M a b
    let u := (U:ℝ)/(w:ℝ)
    let v := (V:ℝ)/(w:ℝ)
    let c := (C:ℝ)/(w:ℝ)
    let u' := D*U/w
    let v' := D*V/w
    let c' := D*C/w
    let p := if plus then u else v
    let q := if plus then c else -v
    let p' := if plus then u' else v'
    let q' := if plus then c' else -v'
    let x := if inner then realInitialCoeffInner v else fun j=>v^j
    let z := if inner then initialCoeffInner D v' else initialCoeffOuter D v'
    |scaledRow D (intCoeffLayers D p' q' v' z i) j-realCoeffLayers p q v x i j|≤1/(2:ℝ)^118 := by
  let D := (2:ℤ)^384
  let w := armScale M a b
  let U := (armNumerators M a b).1
  let V := (armNumerators M a b).2.1
  let C := (armNumerators M a b).2.2
  have hu : 0≤U := mul_nonneg (sub_nonneg.2 ha) hB.le
  have hv : 0≤V := mul_nonneg (sub_nonneg.2 hb) hA.le
  have hc : 0<C := mul_pos hA hB
  have hsum : U+V+C=w := armNumerators_sum M a b
  have hw : 0<w := by omega
  have hD : 0<D := by unfold D; positivity
  have hcast : (D:ℝ)=(2:ℝ)^384 := by
    simpa only [Int.cast_ofNat] using (Int.cast_pow (R:=ℝ) 2 384)
  have hU := floorArmParameter hD hw hu (by omega : U≤w)
  have hV := floorArmParameter hD hw hv (by omega : V≤w)
  have hC := floorArmParameter hD hw hc.le (by omega : C≤w)
  rw [hcast] at hU hV hC
  have hVneg := negParameter hV
  let x := if inner then realInitialCoeffInner ((V:ℝ)/(w:ℝ)) else fun j=>((V:ℝ)/(w:ℝ))^j
  let z := if inner then initialCoeffInner D (D*V/w) else initialCoeffOuter D (D*V/w)
  change |scaledRow D (intCoeffLayers D (if plus then D*U/w else D*V/w)
    (if plus then D*C/w else -(D*V/w)) (D*V/w) z i) j -
    realCoeffLayers (if plus then (U:ℝ)/w else (V:ℝ)/w) (if plus then (C:ℝ)/w else -((V:ℝ)/w))
      ((V:ℝ)/w) x i j|≤_
  split_ifs
  · exact wideCoeffEntry_error _ _ _ inner N i j hi hj hN
      hU.1 hC.1 hV.1 hU.2.1 hC.2.1 hV.2.1 hU.2.2 hC.2.2 hV.2.2
  · exact wideCoeffEntry_error _ _ _ inner N i j hi hj hN
      hV.1 hVneg.1 hV.1 hV.2.1
      (by push_cast; rw [neg_div]; exact hVneg.2.1) hV.2.1 hV.2.2
      (by push_cast; rw [neg_div]; exact hVneg.2.2) hV.2.2

end Response.SATSign
