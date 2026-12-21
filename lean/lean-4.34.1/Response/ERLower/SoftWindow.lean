module

public import Response.ERLower.SoftMass
@[expose] public section

/-! Explicit arithmetic for the isolated-soft budget in ER III and CAVITY.
The graph-to-tree limit is separate; these are estimates within the stated
Poisson star/glued-edge experiment. -/
open Finset Real Response.ER MeasureTheory
noncomputable section
namespace Response.ERLower

structure SoftWindow (m d : ℝ) : Prop where
  size : 100000000000000 ≤ m
  lo : 2*m*log m ≤ d
  hi : d/m ≤ 2*log m+0.001

theorem soft_window {k : ℕ} {d : ℝ} (hk : 100000000000001 ≤ k)
    (hl : 129 ≤ log k) (hw : d ∈ Set.Icc (left k) (right k)) :
    SoftWindow ((k:ℝ)-1) d := by
  let x : ℝ := k
  let m : ℝ := x-1
  have hx : 100000000000001 ≤ x := by
    change (100000000000001:ℝ) ≤ (k:ℝ)
    exact_mod_cast hk
  have hm : 0 < m := by dsimp [m]; linarith
  have hx0 : 0 < x := by linarith
  have hxm : x = m+1 := by unfold m; ring
  have hleft : (2*x-1)*log x-2 ≤ d := hw.1
  have hright : d ≤ (2*x-1)*log x := hw.2
  have hLogMono : log m ≤ log x := log_le_log hm (by rw [hxm]; linarith)
  have hLog : 129 ≤ log x := hl
  refine ⟨by change (100000000000000:ℝ) ≤ x-1; linarith, ?_,?_⟩
  · have h := mul_le_mul_of_nonneg_left hLogMono (show 0 ≤ 2*m by positivity)
    nlinarith only [h,hleft,hxm,hLog]
  have hrat : log x-log m ≤ 1/m := by
    have h := log_le_sub_one_of_pos (div_pos hx0 hm)
    rw [log_div hx0.ne' hm.ne'] at h
    exact h.trans_eq (by rw [hxm]; field_simp; ring)
  have hSat : 2000 * log x ≤ x := by
    have h := log_le_sub_one_of_pos (sqrt_pos.mpr hx0)
    rw [log_sqrt hx0.le] at h
    have hsq : 10000 ≤ √x := (Real.le_sqrt (by norm_num) hx0.le).mpr (by nlinarith only [hx])
    nlinarith only [h,sq_sqrt hx0.le,mul_nonneg
      (show 0 ≤ √x-4000 by linarith) (sqrt_nonneg x)]
  have hxsmall : log x+2 ≤ 0.001*m := by dsimp only [m]; linarith
  have hstep : m*(log x-log m) ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left hrat hm.le
    rwa [show m*(1/m)=1 by field_simp] at h
  rw [div_le_iff₀ hm]
  nlinarith only [hright,hstep,hxsmall,hxm]

theorem window_log_small {m d : ℝ} (h : SoftWindow m d) : log m / m ≤ 0.0000002 := by
  have hm : 0 < m := by linarith [h.size]
  have hs : 10000000 ≤ √m := (Real.le_sqrt (by norm_num) hm.le).mpr (by linarith [h.size])
  have hh := log_le_sub_one_of_pos (sqrt_pos.mpr hm)
  rw [log_sqrt hm.le] at hh
  rw [div_le_iff₀ hm]
  nlinarith only [hh,sq_sqrt hm.le,mul_nonneg
    (show 0 ≤ √m-10000000 by linarith) (sqrt_nonneg m)]

theorem window_small_d {m d : ℝ} (h : SoftWindow m d) :
    0 ≤ d ∧ d / m^2 ≤ 0.000001 := by
  have hm : 0 < m := by linarith [h.size]
  have hm1 : 1 ≤ m := by linarith [h.size]
  have hl := log_nonneg hm1
  have hd : 0 ≤ d := (mul_nonneg (by positivity) hl).trans h.lo
  refine ⟨hd,?_⟩
  have hq : 0.001/m ≤ 0.0000006 := (div_le_iff₀ hm).mpr (by linarith [h.size])
  have hh := div_le_div_of_nonneg_right h.hi hm.le
  rw [div_div,← sq,add_div,mul_div_assoc] at hh
  linarith only [hh,hq,window_log_small h]

theorem window_soft_main {m d : ℝ} (h : SoftWindow m d) :
    0.999/m^2 ≤ exp (-d/m) := by
  have hm : 0 < m := by linarith [h.size]
  have he := add_one_le_exp (-0.001 : ℝ)
  calc
    _ ≤ exp (-0.001)/m^2 := div_le_div_of_nonneg_right (by linarith only [he]) (sq_nonneg m)
    _ = exp (-2*log m-0.001) := by
      rw [show -2*log m-0.001 = (-0.001)-(log m+log m) by ring,exp_sub,exp_add,exp_log hm,sq]
    _ ≤ _ := exp_le_exp.mpr (by rw [neg_div]; linarith only [h.hi])

theorem window_absence_main {m d s : ℝ} (h : SoftWindow m d) (hs : s ≤ 1/m) :
    exp (-2*d*(1-s)/(m+1)) ≤ 2/m^4 := by
  have hm : 0 < m := by linarith [h.size]
  have hm1 : 1 ≤ m := by linarith [h.size]
  have hl := log_nonneg hm1
  have h0 := (window_small_d h).1
  have hfac : 1-2/m ≤ m*(1-s)/(m+1) := by
    have hs' := (le_div_iff₀ hm).mp hs
    rw [le_div_iff₀ (by positivity : 0 < m+1)]
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_left hs' hm.le]
  have hS : 0 ≤ (1-s)/(m+1) := by
    apply div_nonneg
    · have g := (div_le_one hm).mpr hm1
      linarith only [g,hs]
    · positivity
  have h₁ : 4*log m - 8*(log m/m) ≤ 2*d*(1-s)/(m+1) := by
    have g := mul_le_mul_of_nonneg_left hfac (show 0 ≤ 4*log m by positivity)
    have g' := mul_le_mul_of_nonneg_right h.lo (show 0 ≤ 2*((1-s)/(m+1)) by positivity)
    linarith only [g,g',show 4*log m*(1-2/m)=4*log m-8*(log m/m) by ring,
      show 4*log m*(m*(1-s)/(m+1))=(2*m*log m)*(2*((1-s)/(m+1))) by ring,
      show 2*d*(1-s)/(m+1)=d*(2*((1-s)/(m+1))) by ring]
  have hL : 1/2 ≤ log (2:ℝ) := by
    have e := one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
    norm_num at e ⊢
    linarith
  calc
    _ ≤ exp (log 2-4*log m) := exp_le_exp.mpr (by
      rw [show -2*d*(1-s)/(m+1) = -(2*d*(1-s)/(m+1)) by ring]
      linarith only [h₁,hL,window_log_small h])
    _ = _ := by
      rw [exp_sub,exp_log (by norm_num : (0:ℝ)<2),show 4*log m=(4:ℕ)*log m by norm_num,
        exp_natCast_mul,exp_log hm]

theorem window_absence_aux {m d s : ℝ} (h : SoftWindow m d) (hs : s ≤ 1/m) :
    exp (-d*(1-2*s)/m) ≤ 2/m^2 := by
  have hm : 0 < m := by linarith [h.size]
  have hm1 : 2 ≤ m := by linarith [h.size]
  have hl := log_nonneg (by linarith : 1 ≤ m)
  have hr : 0 ≤ 1-2*s := by
    have h2 : (1:ℝ)/m ≤ 1/2 := (div_le_iff₀ hm).mpr (by linarith)
    linarith
  have hd : 2*log m ≤ d/m := (le_div_iff₀ hm).mpr (by linarith [h.lo])
  have hh : 2*log m-4*(log m/m) ≤ d*(1-2*s)/m := by
    have s2 := mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 2)
    have g := mul_le_mul_of_nonneg_left (show 1-2/m ≤ 1-2*s by
      rw [← mul_div_assoc,mul_one] at s2; linarith) (show 0 ≤ 2*log m by positivity)
    have g' := mul_le_mul_of_nonneg_right hd hr
    linarith only [g,g',show 2*log m*(1-2/m)=2*log m-4*(log m/m) by ring,
      show d/m*(1-2*s)=d*(1-2*s)/m by ring]
  have hL : 1/2 ≤ log (2:ℝ) := by
    have e := one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
    norm_num at e ⊢
    linarith
  calc
    _ ≤ exp (log 2-2*log m) := exp_le_exp.mpr (by
      rw [show -d*(1-2*s)/m = -(d*(1-2*s)/m) by ring]
      linarith only [hh,hL,window_log_small h])
    _ = _ := by
      rw [exp_sub,exp_log (by norm_num : (0:ℝ)<2),show 2*log m=(2:ℕ)*log m by norm_num,
        exp_natCast_mul,exp_log hm]

end Response.ERLower

#print axioms Response.ERLower.window_absence_main
