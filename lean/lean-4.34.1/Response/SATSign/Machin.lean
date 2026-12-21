module

public import Response.SATSign.Interval
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
@[expose] public section

namespace Response.SATSign
open Finset Filter
open scoped Topology

private noncomputable def atanTerm (x : ℝ) (i : ℕ) : ℝ :=
  (-1)^i * (x^(2*i+1) / ((2*i+1 : ℕ) : ℝ))

theorem arctan_alt_bounds {x : ℝ} (hx : 0 ≤ x) (hx' : x < 1) (n : ℕ) :
    (∑ i ∈ range (2*n), atanTerm x i) ≤ Real.arctan x ∧
    Real.arctan x ≤ (∑ i ∈ range (2*n+1), atanTerm x i) := by
  have hs : HasSum (atanTerm x) (Real.arctan x) := by
    have hn : ‖x‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hx]
    convert Real.hasSum_arctan hn using 1
    unfold atanTerm
    funext i
    ring
  have hm : Antitone (fun i : ℕ => x^(2*i+1) / ((2*i+1 : ℕ) : ℝ)) := by
    intro i j hij
    have hp : 0 ≤ x^(2*j+1) := pow_nonneg hx _
    have hpi : x^(2*j+1) ≤ x^(2*i+1) := pow_le_pow_of_le_one hx hx'.le (by omega)
    have hd : (0 : ℝ) < ((2*i+1 : ℕ) : ℝ) := by positivity
    have hd' : ((2*i+1 : ℕ) : ℝ) ≤ ((2*j+1 : ℕ) : ℝ) := by
      exact_mod_cast (show 2*i+1 ≤ 2*j+1 by omega)
    exact (div_le_div_of_nonneg_left hp hd hd').trans (div_le_div_of_nonneg_right hpi hd.le)
  exact ⟨hm.alternating_series_le_tendsto hs.tendsto_sum_nat n,
    hm.tendsto_le_alternating_series hs.tendsto_sum_nat n⟩

def atanDen (q : ℤ) (i : ℕ) : ℤ := ((2*i+1 : ℕ) : ℤ) * q^(2*i+1)

def atanGridTerm (d q : ℤ) (i : ℕ) : Box :=
  let a := (-1)^i * d
  ⟨a / atanDen q i, ceilDiv a (atanDen q i)⟩

theorem atanGridTerm_sound (d q : ℤ) (hq : 0 < q) (i : ℕ) :
    (atanGridTerm d q i).Holds d (atanTerm ((q : ℝ)⁻¹) i) := by
  have hd : 0 < atanDen q i := by unfold atanDen; positivity
  have hh := floor_le_div ((-1)^i*d) hd
  have hh' := div_le_ceil ((-1)^i*d) hd
  have ht : (↑((-1)^i*d) : ℝ) / (atanDen q i : ℝ) =
      (d : ℝ) * atanTerm ((q : ℝ)⁻¹) i := by
    simp only [atanDen, atanTerm, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
      Int.cast_natCast, inv_pow]
    ring
  rw [ht] at hh hh'
  exact ⟨hh,hh'⟩

/-- The lower endpoint uses 2n terms, the upper uses 2n+1. -/
def atanGrid (d q : ℤ) (n : ℕ) : Box :=
  ⟨∑ i ∈ range (2*n), (atanGridTerm d q i).lo,
   ∑ i ∈ range (2*n+1), (atanGridTerm d q i).hi⟩

theorem atanGrid_sound (d q : ℤ) (hd : 0 ≤ d) (hq : 1 < q) (n : ℕ) :
    (atanGrid d q n).Holds d (Real.arctan ((q : ℝ)⁻¹)) := by
  have hd' : (0 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hq' : (1 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hq0 : 0 < (q : ℝ) := by linarith
  have hp : 0 ≤ (q : ℝ)⁻¹ := inv_nonneg.mpr hq0.le
  have hp' : (q : ℝ)⁻¹ < 1 := by simpa only [one_div, inv_one] using (one_div_lt_one_div_of_lt zero_lt_one hq')
  have hx := arctan_alt_bounds hp hp' n
  rw [Box.Holds]
  simp only [atanGrid, Int.cast_sum]
  constructor
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left hx.1 hd')
    rw [mul_sum]
    exact sum_le_sum fun i _ => (atanGridTerm_sound d q (by omega) i).1
  · refine (mul_le_mul_of_nonneg_left hx.2 hd').trans ?_
    rw [mul_sum]
    exact sum_le_sum fun i _ => (atanGridTerm_sound d q (by omega) i).2

/-- Machin certificate for the quadrature constant, with all arithmetic
performed on grid d. -/
def piGrid (d : ℤ) : Box :=
  ((atanGrid d 5 60).scale 16).add ((atanGrid d 239 60).scale (-4))

theorem piGrid_sound (d : ℤ) (hd : 0 ≤ d) : (piGrid d).Holds d Real.pi := by
  have ha := Box.holds_scale (a := 16) (atanGrid_sound d 5 hd (by decide) 60)
  have hb := Box.holds_scale (a := -4) (atanGrid_sound d 239 hd (by decide) 60)
  have hh := Box.holds_add ha hb
  norm_num only [Int.cast_ofNat, Int.cast_neg] at hh
  simp only [one_div] at hh
  change (piGrid d).Holds d ((16:ℝ) * Real.arctan 5⁻¹ + (-4:ℝ) * Real.arctan 239⁻¹) at hh
  have h : (16:ℝ) * Real.arctan 5⁻¹ + (-4:ℝ) * Real.arctan 239⁻¹ = Real.pi := by
    linarith [Real.four_mul_arctan_inv_5_sub_arctan_inv_239]
  rwa [h] at hh

end Response.SATSign
