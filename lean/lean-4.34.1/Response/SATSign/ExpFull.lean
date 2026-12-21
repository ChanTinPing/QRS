module

public import Response.SATSign.Exp
public import Response.SATSign.OrbitData
public import Mathlib.Tactic.FieldSimp
@[expose] public section

namespace Response.SATSign

private theorem exp_le_one_add_twice {x : ℝ} (hx : 0 ≤ x) (h1 : x ≤ 1) :
    Real.exp x ≤ 1 + 2*x := by
  have hh := Real.exp_bound' hx h1 (n := 1) (by decide)
  have ht : Real.exp x ≤ 1+x*(1+1) := by simpa using hh
  linarith

private theorem expBox_small (u : ℤ) (hu : 0 ≤ u) (h32 : u ≤ 32 * orbitScale)
    (ht : orbitScale ≤ 4^29 * ((29 : ℕ).factorial : ℤ)) :
    (Box.mk (expLo orbitScale (u / 128) 28)
      (expLo orbitScale (u / 128) 28 + 64)).Holds orbitScale
      (Real.exp ((u : ℝ) / (orbitScale : ℝ) / 128)) := by
  have hd : 0 < orbitScale := by decide
  have hd' : (0 : ℝ) < (orbitScale : ℝ) := by exact_mod_cast hd
  have hd1 : (1 : ℝ) ≤ (orbitScale : ℝ) := by exact_mod_cast (show 1 ≤ orbitScale by decide)
  have h0 : (0 : ℤ) ≤ u / 128 := Int.ediv_nonneg hu (by decide)
  have hc : 4 * (u / 128) ≤ orbitScale := by
    have h := floor_mul_le u (show (0:ℤ)<128 by decide)
    omega
  let x := (u : ℝ) / (orbitScale : ℝ) / 128
  let y := ((u / 128 : ℤ) : ℝ) / (orbitScale : ℝ)
  have hF : ((u / 128 : ℤ) : ℝ) ≤ (u : ℝ)/128 :=
    floor_le_div u (by decide : (0:ℤ)<128)
  have hR : (u : ℝ)/128 - 1 < ((u / 128 : ℤ) : ℝ) :=
    div_sub_one_lt_floor u (by decide : (0:ℤ)<128)
  have hyx : y ≤ x := by
    unfold x y
    rw [div_right_comm]
    exact div_le_div_of_nonneg_right hF hd'.le
  have hxy : (orbitScale : ℝ) * (x-y) ≤ 1 := by
    unfold x y
    have h : (orbitScale : ℝ) * ((u : ℝ) / (orbitScale : ℝ) / 128 -
        ((u/128 : ℤ) : ℝ)/(orbitScale : ℝ)) = (u : ℝ)/128 - ((u/128 : ℤ) : ℝ) := by
      field_simp [hd'.ne']
    rw [h]
    linarith
  have hx1 : x-y ≤ 1 := by
    have hh := mul_le_mul_of_nonneg_right hd1 (sub_nonneg.mpr hyx)
    linarith
  have hy0 : 0 ≤ y := div_nonneg (by exact_mod_cast h0) hd'.le
  have hy1 : y ≤ 1/4 := by
    unfold y
    apply (div_le_iff₀ hd').2
    have hh : 4 * ((u / 128 : ℤ) : ℝ) ≤ (orbitScale : ℝ) := by exact_mod_cast hc
    linarith
  have hey : Real.exp y ≤ 3/2 := by
    have hy' : y ≤ 1 := by linarith
    linarith [exp_le_one_add_twice hy0 hy']
  have h10 := expLo_bounds orbitScale (u/128) 28 hd h0 hc ht
  rcases h10 with ⟨hl,hh⟩
  change ↑(expLo orbitScale (u / 128) 28) ≤ (orbitScale : ℝ) * Real.exp x ∧
    (orbitScale : ℝ) * Real.exp x ≤ (↑(expLo orbitScale (u / 128) 28 + 64) : ℝ)
  change ↑(expLo orbitScale (u / 128) 28) ≤ (orbitScale : ℝ) * Real.exp y at hl
  change (orbitScale : ℝ) * Real.exp y ≤
    (↑(expLo orbitScale (u / 128) 28 + 2 * (↑(28+1 : ℕ) : ℤ) + 2) : ℝ) at hh
  norm_num only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat, Nat.reduceAdd, Int.reduceMul] at hh ⊢
  constructor
  · exact hl.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hyx) hd'.le)
  · have he := mul_le_mul_of_nonneg_left (exp_le_one_add_twice (sub_nonneg.mpr hyx) hx1) (Real.exp_pos y).le
    have hdiff : Real.exp x ≤ Real.exp y * (1 + 2*(x-y)) := by
      calc
        Real.exp x = Real.exp (y+(x-y)) := by congr 1; ring
        _ = Real.exp y * Real.exp (x-y) := Real.exp_add _ _
        _ ≤ _ := he
    have htotal := mul_le_mul_of_nonneg_left hdiff hd'.le
    have h2 := mul_le_mul_of_nonneg_right hey (sub_nonneg.mpr hyx)
    have h3 := mul_le_mul_of_nonneg_left h2 hd'.le
    linarith

def Box.squareGrid (d : ℤ) (I : Box) : Box :=
  ⟨I.lo * I.lo / d, ceilDiv (I.hi * I.hi) d⟩

theorem Box.holds_squareGrid {I : Box} {d : ℤ} {x : ℝ}
    (hd : 0 < d) (h0 : 0 ≤ I.lo) (hx : I.Holds d x) :
    (I.squareGrid d).Holds d (x*x) := by
  have h0' : (0 : ℝ) ≤ (I.lo : ℝ) := by exact_mod_cast h0
  have hx0 : 0 ≤ (d : ℝ) * x := h0'.trans hx.1
  have hd' : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hI : (0 : ℝ) ≤ (I.hi : ℝ) := hx0.trans hx.2
  have h₀ : (I.lo : ℝ) * (I.lo : ℝ) ≤ ((d : ℝ)*x) * ((d : ℝ)*x) :=
    mul_le_mul hx.1 hx.1 h0' hx0
  have h₁ : ((d : ℝ)*x) * ((d : ℝ)*x) ≤ (I.hi : ℝ) * (I.hi : ℝ) :=
    mul_le_mul hx.2 hx.2 hx0 hI
  constructor
  · refine (floor_le_div (I.lo * I.lo) hd).trans ((div_le_iff₀ hd').2 ?_)
    rw [Int.cast_mul]
    convert h₀ using 1; ring
  · refine ((le_div_iff₀ hd').2 ?_).trans (div_le_ceil (I.hi * I.hi) hd)
    rw [Int.cast_mul]
    convert h₁ using 1; ring


theorem expTerm_nonneg (d u : ℤ) (hd : 0 ≤ d) (hu : 0 ≤ u) (n : ℕ) :
    0 ≤ expTerm d u n := by
  induction n with
  | zero => exact hd
  | succ n ih => exact Int.ediv_nonneg (mul_nonneg ih hu) (by positivity)

theorem expLo_ge_scale (d u : ℤ) (hd : 0 ≤ d) (hu : 0 ≤ u) (n : ℕ) :
    d ≤ expLo d u n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [expLo]
    exact le_add_of_le_of_nonneg ih (expTerm_nonneg d u hd hu _)

def Box.invGrid (d : ℤ) (I : Box) : Box := ⟨d*d/I.hi, ceilDiv (d*d) I.lo⟩

theorem Box.holds_invGrid {I : Box} {d : ℤ} {x : ℝ}
    (hd : 0 < d) (hI : 0 < I.lo) (hx : I.Holds d x) :
    (I.invGrid d).Holds d x⁻¹ := by
  have hd' : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hI' : (0 : ℝ) < (I.lo : ℝ) := by exact_mod_cast hI
  have hdx : 0 < (d : ℝ) * x := hI'.trans_le hx.1
  have hy' : (0 : ℝ) < (I.hi : ℝ) := hdx.trans_le hx.2
  have hy : 0 < I.hi := by exact_mod_cast hy'
  have hxp : 0 < x := pos_of_mul_pos_right hdx hd'.le
  constructor
  · refine (floor_le_div (d*d) hy).trans ((div_le_iff₀ hy').2 ?_)
    rw [Int.cast_mul, ← div_eq_mul_inv]
    have hh := mul_le_mul_of_nonneg_left hx.2 hd'.le
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hxp).2
    convert hh using 1; ring
  · refine ((le_div_iff₀ hI').2 ?_).trans (div_le_ceil (d*d) hI)
    rw [Int.cast_mul, ← div_eq_mul_inv]
    have hh := mul_le_mul_of_nonneg_left hx.1 hd'.le
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hxp).2
    convert hh using 1; ring

def Box.squareRepeat (d : ℤ) : ℕ → Box → Box
  | 0, I => I
  | n+1, I => (Box.squareRepeat d n I).squareGrid d

theorem Box.squareGrid_lo {I : Box} {d : ℤ} (hd : 0 < d) (hI : d ≤ I.lo) :
    d ≤ (I.squareGrid d).lo :=
  Int.le_ediv_of_mul_le hd (mul_le_mul hI hI hd.le (hd.le.trans hI))

theorem Box.squareRepeat_sound {I : Box} {d : ℤ} {x : ℝ}
    (hd : 0 < d) (hI : d ≤ I.lo) (hx : I.Holds d x) (n : ℕ) :
    let J := I.squareRepeat d n
    d ≤ J.lo ∧ J.Holds d (x ^ (2^n : ℕ)) := by
  induction n with
  | zero => simpa [Box.squareRepeat] using And.intro hI hx
  | succ n ih =>
    dsimp only at ih ⊢
    rw [Box.squareRepeat, pow_succ (2:ℕ), Nat.mul_two, pow_add]
    exact ⟨Box.squareGrid_lo hd ih.1, Box.holds_squareGrid hd (hd.le.trans ih.1) ih.2⟩

def expPositive (u : ℤ) : Box :=
  let a := expLo orbitScale (u / 128) 28
  (Box.mk a (a+64)).squareRepeat orbitScale 7

def expEnclosure (u : ℤ) : Box :=
  if 0 ≤ u then expPositive u else (expPositive (-u)).invGrid orbitScale

theorem expPositive_sound (u : ℤ) (hu : 0 ≤ u) (h32 : u ≤ 32*orbitScale) :
    orbitScale ≤ (expPositive u).lo ∧
    (expPositive u).Holds orbitScale (Real.exp ((u : ℝ)/(orbitScale : ℝ))) := by
  have hd : 0 < orbitScale := by decide
  have ht : orbitScale ≤ 4^29 * ((29 : ℕ).factorial : ℤ) := by decide +kernel
  have h0 : 0 ≤ u/128 := Int.ediv_nonneg hu (by decide)
  have step := Box.squareRepeat_sound hd (expLo_ge_scale orbitScale _ hd.le h0 28)
    (expBox_small u hu h32 ht) 7
  change orbitScale ≤ (expPositive u).lo ∧
    (expPositive u).Holds orbitScale
      (Real.exp ((u : ℝ)/(orbitScale : ℝ)/128)^ (2^7 : ℕ)) at step
  rw [← Real.exp_natCast_mul] at step
  have hx : ((2^7 : ℕ) : ℝ) * ((u : ℝ) / (orbitScale : ℝ) / 128) = (u : ℝ)/(orbitScale : ℝ) := by
    norm_num
    ring
  rwa [hx] at step

theorem expEnclosure_sound (u : ℤ) (hu : |u| ≤ 32 * orbitScale) :
    (expEnclosure u).Holds orbitScale (Real.exp ((u : ℝ)/(orbitScale : ℝ))) := by
  unfold expEnclosure
  split_ifs with h
  · rw [abs_of_nonneg h] at hu
    exact (expPositive_sound u h hu).2
  · rw [abs_of_neg (lt_of_not_ge h)] at hu
    obtain ⟨hp,hh⟩ := expPositive_sound (-u) (by omega) hu
    have hd : 0 < orbitScale := by decide
    have ht := Box.holds_invGrid hd (hd.trans_le hp) hh
    simpa only [Int.cast_neg, neg_div, Real.exp_neg, inv_inv] using ht

end Response.SATSign

