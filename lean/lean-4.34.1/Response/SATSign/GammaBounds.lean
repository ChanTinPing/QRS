module

public import Response.SATSign.MeshBase
public import Response.SATSign.GammaWeights
public import Mathlib.Tactic.FieldSimp
@[expose] public section

namespace Response.SATSign

def Box.minusInv (d : ℤ) (I : Box) : Box :=
  ⟨I.lo-ceilDiv (d*d) I.lo,I.hi-(d*d)/I.hi⟩

def Box.plusInv (d : ℤ) (I : Box) : Box :=
  ⟨I.lo+(d*d)/I.lo,I.hi+ceilDiv (d*d) I.hi⟩

private theorem plus_inv_scaled_mono {d x y : ℝ} (hd : 0 < d) (hx : d ≤ x) (hxy : x ≤ y) :
    x+d*d/x ≤ y+d*d/y := by
  have h0 := hd.trans_le hx
  have h1 := h0.trans_le hxy
  have hm : d*d ≤ x*y := mul_le_mul hx (hx.trans hxy) hd.le h0.le
  have hf : y+d*d/y-(x+d*d/x) = (y-x)*(1-(d*d)/(x*y)) := by
    field_simp [h0.ne',h1.ne']
    ring
  apply sub_nonneg.mp
  rw [hf]
  exact mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr ((div_le_one (mul_pos h0 h1)).2 hm))

private theorem scaled_mul_inv {d q : ℝ} (hd : 0 < d) :
    d*q⁻¹ = (d*d)/(d*q) := by
  by_cases hq : q = 0
  · simp [hq]
  · field_simp [hd.ne',hq]

theorem Box.holds_minusInv {d : ℤ} {I : Box} {q : ℝ}
    (hd : 0 < d) (hi : 0 < I.lo) (h : I.Holds d q) :
    (I.minusInv d).Holds d (q-q⁻¹) := by
  have hd' : (0 : ℝ) < (d:ℝ) := by exact_mod_cast hd
  have hl : (0 : ℝ) < (I.lo : ℝ) := by exact_mod_cast hi
  have hm := hl.trans_le h.1
  have hu := hm.trans_le h.2
  have hI : 0 < I.hi := by exact_mod_cast hu
  have hr₁ := div_le_ceil (d*d) hi
  have hr₂ := floor_le_div (d*d) hI
  rw [Int.cast_mul] at hr₁ hr₂
  have hl' := div_le_div_of_nonneg_left (mul_nonneg hd'.le hd'.le) hl h.1
  have hu' := div_le_div_of_nonneg_left (mul_nonneg hd'.le hd'.le) hm h.2
  change ↑(I.lo-ceilDiv (d*d) I.lo) ≤ (d:ℝ)*(q-q⁻¹) ∧
    (d:ℝ)*(q-q⁻¹) ≤ ↑(I.hi-(d*d)/I.hi)
  rw [mul_sub,scaled_mul_inv hd']
  push_cast
  exact ⟨by linarith [h.1],by linarith [h.2]⟩

theorem Box.holds_plusInv {d : ℤ} {I : Box} {q : ℝ}
    (hd : 0 < d) (hi : d ≤ I.lo) (h : I.Holds d q) :
    (I.plusInv d).Holds d (q+q⁻¹) := by
  have hd' : (0 : ℝ) < (d:ℝ) := by exact_mod_cast hd
  have hl : (d:ℝ) ≤ (I.lo : ℝ) := by exact_mod_cast hi
  have hI : 0 < I.hi := by exact_mod_cast hd'.trans_le (hl.trans (h.1.trans h.2))
  have hr₁ := floor_le_div (d*d) (hd.trans_le hi)
  have hr₂ := div_le_ceil (d*d) hI
  rw [Int.cast_mul] at hr₁ hr₂
  have hl' := plus_inv_scaled_mono hd' hl h.1
  have hu' := plus_inv_scaled_mono hd' (hl.trans h.1) h.2
  change ↑(I.lo+(d*d)/I.lo) ≤ (d:ℝ)*(q+q⁻¹) ∧
    (d:ℝ)*(q+q⁻¹) ≤ ↑(I.hi+ceilDiv (d*d) I.hi)
  rw [mul_add,scaled_mul_inv hd']
  push_cast
  constructor
  · exact (add_le_add_right hr₁ _).trans hl'
  · exact hu'.trans (add_le_add_right hr₂ _)

/-- Enclose the positive reciprocal times a nonnegative integer without
rounding twice. The two prospective denominators may be checked by the
finite arithmetic script. -/
def Box.invScale (d c : ℤ) (I : Box) : Box :=
  ⟨c*d*d/I.hi,ceilDiv (c*d*d) I.lo⟩

theorem Box.holds_invScale {d c : ℤ} {I : Box} {q : ℝ}
    (hd : 0 < d) (hc : 0 ≤ c) (hI : 0 < I.lo) (h : I.Holds d q) :
    (I.invScale d c).Holds d ((c:ℝ)/q) := by
  have hd' : (0 : ℝ) < (d:ℝ) := by exact_mod_cast hd
  have hc' : (0 : ℝ) ≤ (c:ℝ) := by exact_mod_cast hc
  have hI' : (0 : ℝ) < (I.lo:ℝ) := by exact_mod_cast hI
  have hq := hI'.trans_le h.1
  have hs := hq.trans_le h.2
  have hhi : 0 < I.hi := by exact_mod_cast hs
  have hscale : (d:ℝ)*((c:ℝ)/q) = (c:ℝ)*(d:ℝ)*(d:ℝ)/((d:ℝ)*q) := by
    have hq' : 0 < q := pos_of_mul_pos_right hq hd'.le
    field_simp [hd'.ne',hq'.ne']
  have h0 : 0 ≤ (c:ℝ)*(d:ℝ)*(d:ℝ) := by positivity
  constructor
  · refine (floor_le_div (c*d*d) hhi).trans ?_
    rw [Int.cast_mul,Int.cast_mul,hscale]
    exact div_le_div_of_nonneg_left h0 hq h.2
  · refine le_trans ?_ (div_le_ceil (c*d*d) hI)
    rw [Int.cast_mul,Int.cast_mul,hscale]
    exact div_le_div_of_nonneg_left h0 hI' h.1

/-- One parity step for gamma weights stores the exact rational ratio,
not a floating-point evaluation of Gamma. -/
def gammaMeshStep (n j : ℕ) (I : Box) : Box :=
  (I.scale ((j^2+16*n^2 : ℕ) : ℤ)).divPos ((64*(n+1)*(n+2) : ℕ) : ℤ)

theorem gammaMeshStep_sound (n j : ℕ) (hnz : spectralZ n ((j:ℝ)/8) ≠ 0)
    {I : Box} (h : I.Holds meshScale (gammaWeight n ((j:ℝ)/8))) :
    (gammaMeshStep n j I).Holds meshScale (gammaWeight (n+2) ((j:ℝ)/8)) := by
  have h0 : (0:ℤ) < ((64*(n+1)*(n+2) : ℕ) : ℤ) := by positivity
  have hh := Box.holds_divPos h0 (Box.holds_scale (a:=((j^2+16*n^2 : ℕ) : ℤ)) h)
  rw [gammaWeight_step hnz]
  have harg :
      (((↑(j^2+16*n^2 : ℕ) : ℤ) : ℝ) * gammaWeight n ((j:ℝ)/8)) /
        ((↑(64*(n+1)*(n+2) : ℕ) : ℤ) : ℝ) =
      ((((n:ℝ)/2)^2+((j:ℝ)/8)^2)/((n+1 : ℕ)*(n+2 : ℕ) : ℝ)) *
        gammaWeight n ((j:ℝ)/8) := by
    push_cast
    have hn1 : (↑n : ℝ)+1 ≠ 0 := by positivity
    have hn2 : (↑n : ℝ)+2 ≠ 0 := by positivity
    field_simp [hn1,hn2]; ring
  rw [← harg]
  exact hh

end Response.SATSign
