module


public import BookSingleSurvivalMarkedAverage
public import BookSingleSurvivalPrefixMultiplierRates
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM
open JSP960.BookSingleSurvival MarkedAverage OffPathEnvelope WitnessMass
open Filter Asymptotics
open scoped Topology
noncomputable section

def t4Depth (q : ℝ) (n : ℕ) : ℕ := ⌈(q+25)*Real.log (n:ℝ)/Real.log 2⌉₊

theorem t4Depth_pos (q : ℝ) (hq : 0≤q) {n : ℕ} (hn : 2≤n) : 0<t4Depth q n := by
  have hn' : (1:ℝ)<n := by exact_mod_cast (show 1<n by omega)
  have h := Nat.le_ceil ((q+25)*Real.log (n:ℝ)/Real.log 2)
  by_contra! hz
  have hh : (t4Depth q n:ℝ)=0 := by exact_mod_cast Nat.eq_zero_of_le_zero hz
  change _ ≤ (t4Depth q n:ℝ) at h
  rw [hh] at h
  have h1 : 0<Real.log (n:ℝ) := Real.log_pos hn'
  have h2 : 0<Real.log 2 := Real.log_pos (by norm_num)
  exact (not_lt_of_ge h) (by positivity)

theorem t4_depth_collision_tail (q : ℝ) (_hq : 0≤q)
    {n B : ℕ} (hn : 3≤n) {D : ℝ} (hD : 0<D) (hDhi : D≤n) (hB : (B:ℝ)≤2*D) :
    2*((scale D)^3/((3:ℝ)/4)^2)*coeff (4*(B:ℝ)*timeBudget D) (t4Depth q n) ≤ (n:ℝ)^(-q) := by
  let x : ℝ := n
  let d := t4Depth q n
  have hx3 : 3≤x := by dsimp [x]; exact_mod_cast hn
  have hx : 0<x := by linarith
  have hDscale : scale D≤x^2 := by
    dsimp only [scale]
    have hh : x≤x^2/3 := by nlinarith [mul_nonneg (show 0≤x-3 by linarith) (show 0≤x by positivity)]
    nlinarith only [hx3, hDhi,hh]
  have hD0 : 0≤scale D := (scale_pos hD.le).le
  have hExp : x^(q+25)≤(2:ℝ)^d := by
    rw [Real.rpow_def_of_pos hx,←Real.rpow_natCast,Real.rpow_def_of_pos (by norm_num : 0<(2:ℝ))]
    apply Real.exp_le_exp.mpr
    have hLog := Real.log_pos (by norm_num : (1:ℝ)<2)
    have hCeil := (div_le_iff₀ hLog).mp (Nat.le_ceil ((q+25)*Real.log x/Real.log 2))
    change _ ≤ (d:ℝ)*Real.log 2 at hCeil
    linarith only [hCeil,show Real.log x*(q+25)=(q+25)*Real.log x by ring,
      show Real.log 2*(d:ℝ)=(d:ℝ)*Real.log 2 by ring]
  have h := long_depth_tail B D hD 2 d (by simpa using hB)
  have hTop : 2*((scale D)^3/((3:ℝ)/4)^2)*(scale D)^8≤x^(25:ℕ) := by
    calc
      _ = (32:ℝ)/9*(scale D)^11 := by ring
      _ ≤ (32:ℝ)/9*(x^2)^11 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hD0 hDscale _) (by norm_num)
      _ = ((32:ℝ)/9)*x^22 := by ring
      _ ≤ x^3*x^22 := mul_le_mul_of_nonneg_right
        ((by norm_num : (32:ℝ)/9≤3^3).trans (pow_le_pow_left₀ (by norm_num) hx3 3)) (by positivity)
      _ = _ := by ring
  calc
    _ ≤ 2*(((scale D)^3/((3:ℝ)/4)^2)*(scale D)^(4*2) / (2:ℝ)^d)  := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left h (by norm_num)
    _ = (2*((scale D)^3/((3:ℝ)/4)^2)*(scale D)^8)/(2:ℝ)^d := by ring
    _ ≤ x^(25:ℕ) / x^(q+25) := by
      exact (div_le_div_of_nonneg_right hTop (by positivity)).trans
        (div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hx _) hExp)
    _ = _ := by
      rw [←Real.rpow_natCast,←Real.rpow_sub hx]
      norm_num
      ring

end
end JSP960.BookPrivateCavity.SameM

