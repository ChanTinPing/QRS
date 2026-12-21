module

public import Response.SATSign.BetaCoefficients
public import Response.SATSign.Interval
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.FieldSimp
@[expose] public section

namespace Response.SATSign
open Complex

def coeffGridStep (n j h : ℕ) (a : ℤ × ℤ) : ℤ × ℤ :=
  let w : ℤ := 8*(h:ℤ)-4*(n:ℤ)
  let D : ℤ := 8*((h:ℤ)+1)
  ((a.1*w+a.2*j)/D,(a.2*w-a.1*j)/D)

noncomputable def asComplex (a : ℤ × ℤ) : ℂ := ⟨a.1,a.2⟩

/-- The integer recurrence rounds each Cartesian component of the complex
binomial coefficient down by less than one grid unit. -/
theorem coeffGridStep_error (n j h : ℕ) (a : ℤ × ℤ) :
    ‖asComplex (coeffGridStep n j h a) -
      ((h:ℂ)-spectralZ n ((j:ℝ)/8))/(h+1:ℕ) * asComplex a‖ ≤ 2 := by
  let w : ℤ := 8*(h:ℤ)-4*(n:ℤ)
  let D : ℤ := 8*((h:ℤ)+1)
  let R : ℤ := a.1*w+a.2*j
  let I' : ℤ := a.2*w-a.1*j
  have hD : 0 < D := by unfold D; positivity
  have hratio : ((h:ℂ)-spectralZ n ((j:ℝ)/8))/(h+1:ℕ) =
      ((w:ℝ)/(D:ℝ) : ℝ) - (((j:ℝ)/(D:ℝ) : ℝ):ℂ)*I := by
    push_cast
    unfold spectralZ w D
    push_cast
    have hc : 0 < (h:ℝ)+1 := by positivity
    field_simp [show (↑h:ℂ)+1 ≠ 0 by
      have h' : ((↑h:ℝ)+1) ≠ 0 := hc.ne'
      exact_mod_cast h']
    ring
  rw [hratio]
  have hr : (((w:ℝ)/(D:ℝ) : ℝ) - (((j:ℝ)/(D:ℝ) : ℝ):ℂ)*I) * asComplex a =
      ⟨(R:ℝ)/(D:ℝ),(I':ℝ)/(D:ℝ)⟩ := by
    apply Complex.ext <;>
      simp [asComplex,R,I',Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im] <;>
      ring
  rw [hr]
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  change |(↑(R/D : ℤ):ℝ) - (R:ℝ)/(D:ℝ)| + |(↑(I'/D : ℤ):ℝ) - (I':ℝ)/(D:ℝ)| ≤ 2
  have hR := floor_le_div R hD
  have hI := floor_le_div I' hD
  have hR' := div_sub_one_lt_floor R hD
  have hI' := div_sub_one_lt_floor I' hD
  rw [abs_of_nonpos (sub_nonpos.mpr hR),abs_of_nonpos (sub_nonpos.mpr hI)]
  linarith

def coefficientGrid (d : ℤ) (n j : ℕ) : ℕ → ℤ × ℤ
  | 0 => (d,0)
  | h+1 => coeffGridStep n j h (coefficientGrid d n j h)

theorem coefficientGrid_error_succ (d : ℤ) (n j h : ℕ) :
    let z := spectralZ n ((j:ℝ)/8);
    let a := asComplex (coefficientGrid d n j h);
    let step := ((h:ℂ)-z)/(h+1:ℕ);
    ‖asComplex (coefficientGrid d n j (h+1)) - (d:ℂ)*betaCoeff z (h+1)‖ ≤
     2 + ‖step‖*‖a-(d:ℂ)*betaCoeff z h‖ := by
  dsimp only
  let z := spectralZ n ((j:ℝ)/8)
  let a := asComplex (coefficientGrid d n j h)
  let step := ((h:ℂ)-z)/(h+1:ℕ)
  let next := asComplex (coeffGridStep n j h (coefficientGrid d n j h))
  change ‖next - (d:ℂ)*betaCoeff z (h+1)‖ ≤ 2 + ‖step‖*‖a-(d:ℂ)*betaCoeff z h‖
  have he := coeffGridStep_error n j h (coefficientGrid d n j h)
  have hx : next-(d:ℂ)*betaCoeff z (h+1) =
      (next-step*a)+step*(a-(d:ℂ)*betaCoeff z h) := by
    rw [betaCoeff]
    dsimp [step]
    ring
  rw [hx]
  refine (norm_add_le _ _).trans ?_
  rw [Complex.norm_mul]
  exact add_le_add he le_rfl


noncomputable def coeffMajorant (h : ℕ) : ℝ := ((h+23).choose 23 : ℕ)

theorem coeffMajorant_pos (h : ℕ) : 1 ≤ coeffMajorant h := by
  have hp : 0 < (h+23).choose 23 := Nat.choose_pos (by omega)
  unfold coeffMajorant
  exact_mod_cast (show 1 ≤ (h+23).choose 23 by omega)

theorem coeffMajorant_step (h : ℕ) :
    ((h:ℝ)+24)/((h:ℝ)+1) * coeffMajorant h = coeffMajorant (h+1) := by
  have hh := Nat.choose_mul_succ_eq (h+23) 23
  rw [show h+23+1-23=h+1 by omega,
    show h+23+1=h+1+23 by omega] at hh
  have hc : coeffMajorant h * ((h:ℝ)+24) = coeffMajorant (h+1)*((h:ℝ)+1) := by
    unfold coeffMajorant
    have hh' : ((h+23).choose 23:ℝ) * ((h+1+23:ℕ):ℝ) =
        ((h+1+23).choose 23 : ℝ) * ((h+1:ℕ):ℝ) := by exact_mod_cast hh
    push_cast at hh'
    linarith
  field_simp
  linarith

theorem spectralZ_mesh_bound {n j : ℕ} (hn : n ≤ 32) (hj : j ≤ 128) :
    ‖spectralZ n ((j:ℝ)/8)‖ ≤ 23 := by
  have h : ‖spectralZ n ((j:ℝ)/8)‖^2 = ((n:ℝ)/2)^2+((j:ℝ)/8)^2 := by
    rw [pow_two,Complex.norm_mul_self_eq_normSq]
    unfold spectralZ Complex.normSq
    simp
    ring
  have hn' : (n:ℝ) ≤ 32 := by exact_mod_cast hn
  have hj' : (j:ℝ) ≤ 128 := by exact_mod_cast hj
  have hn2 := pow_le_pow_left₀ (show (0:ℝ) ≤ (n:ℝ)/2 by positivity)
    (show (n:ℝ)/2 ≤ 16 by linarith) 2
  have hj2 := pow_le_pow_left₀ (show (0:ℝ) ≤ (j:ℝ)/8 by positivity)
    (show (j:ℝ)/8 ≤ 16 by linarith) 2
  nlinarith [Complex.norm_nonneg (spectralZ n ((j:ℝ)/8))]

private theorem step_ratio_norm_le {z : ℂ} (hz : ‖z‖ ≤ 23) (h : ℕ) :
    ‖((h:ℂ)-z)/(h+1:ℕ)‖ ≤ ((h:ℝ)+24)/((h:ℝ)+1) := by
  rw [norm_div,Complex.norm_natCast]
  push_cast
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine (norm_sub_le _ _).trans ?_
  rw [Complex.norm_natCast]
  linarith

theorem coefficientGrid_error (d : ℤ) {n j : ℕ} (hn : n ≤ 32) (hj : j ≤ 128) (h : ℕ) :
    ‖asComplex (coefficientGrid d n j h)-(d:ℂ)*betaCoeff (spectralZ n ((j:ℝ)/8)) h‖ ≤
      2*(h:ℝ)*coeffMajorant h := by
  induction h with
  | zero =>
    have hz : asComplex (coefficientGrid d n j 0) = (d:ℂ) := by
      apply Complex.ext <;> simp [asComplex,coefficientGrid]
    simp [hz,betaCoeff]
  | succ h ih =>
    have hh := coefficientGrid_error_succ d n j h
    dsimp only at hh
    have hr := step_ratio_norm_le (spectralZ_mesh_bound hn hj) h
    have hp : 0 ≤ ((h:ℝ)+24)/((h:ℝ)+1) := by positivity
    refine hh.trans ?_
    have hb := mul_le_mul hr ih (norm_nonneg _) hp
    have hb' :
        ((h:ℝ)+24)/((h:ℝ)+1) * (2*(h:ℝ)*coeffMajorant h) =
          2*(h:ℝ)*coeffMajorant (h+1) := by rw [← coeffMajorant_step h]; ring
    rw [hb'] at hb
    push_cast at hb ⊢
    nlinarith [coeffMajorant_pos (h+1)]

end Response.SATSign

