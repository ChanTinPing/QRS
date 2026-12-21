module

public import Response.Cube.Logs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
@[expose] public section

noncomputable section
namespace Response.Cube
set_option maxHeartbeats 1600000

variable {x τ b q : ℝ} {d t B H : ℕ}

/-- An auxiliary scale x with d = x^3000 leaves a margin for the
unknown absolute exponent in the tree work estimate. -/
theorem power_row (hx : 4 ≤ x) (hd : (d:ℝ) = x^3000)
    (ht : (t:ℝ) ≤ x^2001) (hB : (B:ℝ) ≤ x^31) (hH : (H:ℝ) ≤ x^91)
    (hp : 0 < τ) (hu : τ ≤ 1/x^999) :
    rowCost d t (2*H+B) τ ≤ 24 / x^800 := by
  have h : 1 ≤ x := by linarith
  have h0 : 0 < x := by linarith
  have j : ((2*H+B:ℕ) : ℝ) ≤ x^92 := by
    push_cast
    have e : (B:ℝ) ≤ x^91 := hB.trans (pow_le_pow_right₀ h (by decide))
    rw [show (92:ℕ) = 91 + 1 by decide,pow_succ]
    nlinarith [pow_nonneg h0.le 91]
  have j' : ((2*H+B:ℕ) : ℝ) + 1 ≤ 2*x^92 := by
    linarith [one_le_pow₀ (n:=92) h]
  have j'' : ((2*H+B:ℕ) : ℝ) + 1 +
      ((2*H+B:ℕ) : ℝ) * (((2*H+B:ℕ) : ℝ) * 4) ≤ 6*x^184 := by
    have le := mul_le_mul j (mul_le_mul_of_nonneg_right j (by norm_num : (0:ℝ)≤4))
      (by positivity) (by positivity)
    have ll : x^92 ≤ x^184 := pow_le_pow_right₀ h (by decide)
    linarith
  apply le_trans (b := (x^3000 * (x^92*3*(1/x^999)^4) +
    x^92 * ((2*x^92)*3) * (1/x^999)^3) +
    (6*x^184*(2*(1/x^999)) + x^2001*(2*(1/x^999)^3)))
  · unfold rowCost
    rw [hd]
    gcongr
  · field_simp
    ring_nf
    linarith only [one_le_pow₀ (n:=2013) h,
      pow_le_pow_right₀ h (show (1817:ℕ) ≤ 2013 by decide),
      pow_le_pow_right₀ h (show (1909:ℕ) ≤ 2013 by decide),
      pow_le_pow_right₀ h (show (1998:ℕ) ≤ 2013 by decide)]

theorem power_budget (hx : 32 ≤ x) (hd : (d:ℝ) = x^3000)
    (ht : (t:ℝ) ≤ x^2001) (hB : (B:ℝ) ≤ x^31) (hH : (H:ℝ) ≤ x^91)
    (hp : 0 < τ) (hu : τ ≤ 1/x^999) (hb : 1/x^2 ≤ b) (hq : q ≤ 1/x^6) :
    B * rowCost d t (2*H+B) τ + q ≤ (1/x)*b^2 := by
  have h : 1 ≤ x := by linarith
  have h0 : 0 < x := by linarith
  calc
    _ ≤ x^31 * (24 / x^800) + 1/x^6 := by
      have z := power_row (by linarith : 4 ≤ x) hd ht hB hH hp hu
      have nn : 0 ≤ rowCost d t (2*H+B) τ := by unfold rowCost; positivity
      gcongr
    _ ≤ 1/x * (1/x^2)^2 := by
      field_simp
      ring_nf
      linarith [one_le_pow₀ (n:=763) h,
        mul_le_mul_of_nonneg_right hx (pow_nonneg h0.le 763)]
    _ ≤ _ := by gcongr

theorem power_small (hx : 32 ≤ x) (hH : (H:ℝ) ≤ x^91)
    (hp : 0 < τ) (hu : τ ≤ 1/x^999) : 4*(H:ℝ)*τ ≤ 1/4 := by
  have h : 1 ≤ x := by linarith
  have h0 : 0 < x := by linarith
  calc
    _ ≤ 4*x^91*(1/x^999) := by gcongr
    _ ≤ _ := by
      field_simp
      linarith [pow_le_pow_right₀ h (show (1:ℕ) ≤ 908 by decide)]

def trials (t : ℕ) := ⌊(t:ℝ)^2 / 8⌋₊
def cutoff (t : ℕ) (τ : ℝ) := ⌈2 * (trials t:ℝ) * τ^2⌉₊
def work (x : ℝ) := ⌈x^30⌉₊
def threshold (x : ℝ) := ⌈x^90⌉₊

theorem trial_limits (ht : 8 ≤ (t:ℝ)) :
    (t:ℝ)^2/16 ≤ trials t ∧ (trials t:ℝ) ≤ (t:ℝ)^2/8 := by
  unfold trials
  exact ⟨by nlinarith [Nat.lt_floor_add_one ((t:ℝ)^2/8)],Nat.floor_le (by positivity)⟩

theorem ceil_powers (hx : 32 ≤ x) :
    (work x:ℝ) ≤ x^31 ∧ (threshold x:ℝ) ≤ x^91 ∧ x^90 ≤ threshold x := by
  have h : 1 ≤ x := by linarith
  have f : ∀ n : ℕ, (⌈x^n⌉₊:ℝ) ≤ x^(n+1) := by
    intro n
    have a := one_le_pow₀ (n:=n) h
    rw [pow_succ]
    nlinarith [Nat.ceil_lt_add_one (zero_le_one.trans a)]
  exact ⟨f 30,f 90,Nat.le_ceil _⟩

theorem cutoff_bound (hx : 32 ≤ x) (ht : (t:ℝ) ≤ x^2001)
    (hp : 0 < τ) (hu : τ ≤ 1/x^999) : (cutoff t τ:ℝ) ≤ x^2006 := by
  have h : 1 ≤ x := by linarith
  have h0 : 0 < x := by linarith
  have l : (trials t:ℝ) ≤ (t:ℝ)^2/8 := Nat.floor_le (by positivity)
  unfold cutoff
  apply le_trans (Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * (trials t:ℝ) * τ^2)).le
  calc
    _ ≤ 2 * ((x^2001)^2/8) * (1/x^999)^2 + 1 := by
      have a : (trials t:ℝ) ≤ (x^2001)^2/8 := l.trans (by gcongr)
      gcongr
    _ ≤ _ := by
      field_simp
      ring_nf
      linarith [one_le_pow₀ (n:=2004) h, pow_le_pow_right₀ h (show (2005:ℕ) ≤ 2006 by decide),
        mul_le_mul_of_nonneg_right hx (pow_nonneg h0.le 2004)]

theorem selection_cap (hx : 32 ≤ x) (ht : x^2000 ≤ (t:ℝ)) (ht' : (t:ℝ) ≤ x^2001)
    (hp : 0 < τ) (hu : τ ≤ 1/x^999) :
    trials t + work x * cutoff t τ * 3 +
      (work x * cutoff t τ * 3 / (threshold x + 1)) * t < t.choose 2 := by
  let A := work x * cutoff t τ * 3
  let R := A / (threshold x + 1)
  have h : 1 ≤ x := by linarith
  have h0 : 0 < x := by linarith
  have low : 8 ≤ (t:ℝ) := by
    have e : x ≤ x^2000 := by simpa using pow_le_pow_right₀ h (show (1:ℕ) ≤ 2000 by decide)
    linarith
  obtain ⟨wb,th,th'⟩ := ceil_powers hx
  have a : (A:ℝ) ≤ x^2038 := by
    unfold A
    push_cast
    have u := cutoff_bound hx ht' hp hu
    calc
      _ ≤ x^31 * x^2006 * 3 := by gcongr
      _ ≤ _ := by
        linarith [mul_le_mul_of_nonneg_right hx (pow_nonneg h0.le 2037),
          pow_nonneg h0.le 2037]
  have r : (R:ℝ) ≤ x^1948 := by
    apply le_trans Nat.cast_div_le
    push_cast
    rw [div_le_iff₀ (by positivity)]
    exact a.trans (le_trans (by ring_nf; exact le_rfl : x^2038 ≤ x^1948*x^90)
      (mul_le_mul_of_nonneg_left (by linarith) (by positivity)))
  have c : 8*((A:ℝ)+R*t) ≤ (t:ℝ)^2 := by
    calc
      _ ≤ 8*(x^2038+x^1948*x^2001) := by gcongr
      _ ≤ (x^2000)^2 := by
        linarith only [pow_le_pow_right₀ h (show (2038:ℕ) ≤ 3949 by decide),
          mul_le_mul_of_nonneg_right hx (pow_nonneg h0.le 3949),
          pow_nonneg h0.le 3949, pow_le_pow_right₀ h (show (3950:ℕ) ≤ 4000 by decide)]
      _ ≤ _ := by gcongr
  have sum : 4*(trials t + A + R*t) ≤ t^2 := by
    have z : 4*((trials t:ℝ) + A + R*t) ≤ (t:ℝ)^2 := by linarith [(trial_limits low).2]
    exact_mod_cast z
  have tt : 8 ≤ t := by exact_mod_cast low
  change trials t + A + R*t < _
  rw [Nat.choose_two_right,Nat.mul_sub,Nat.mul_one,← pow_two]
  have sq : 8*t ≤ t^2 := by simpa only [pow_two] using Nat.mul_le_mul_right t tt
  omega

end Response.Cube
