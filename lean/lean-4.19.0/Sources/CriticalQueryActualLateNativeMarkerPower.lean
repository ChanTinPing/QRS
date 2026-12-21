module

public import CriticalQueryActualLateNativeMarkerBudget
@[expose] public section

/-! Algebraic cash-out of the true marked FIFO budget. The exponents
are strict and all finite stencil factors are paid before n tends to
infinity. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Filter JSP960.BookJointSurvival.Timeline
open scoped Topology
set_option linter.unnecessarySeqFocus false
noncomputable section

def nativeMarkerMaxPower (depth radius : ℕ) : ℕ := max 2 (max (depth+1) (radius+1))

theorem native_marker_scale_dilate
    (B C E x : ℝ) (s depth radius : ℕ)
    (hx : 1≤x) (hB : 0≤B) (hC : 0≤C) (hE : 0≤E)
    (hBx : B≤x) (hCx : C≤x) (hEx : E≤x) :
    nativeMarkerScale B C E s depth radius≤
      nativeMarkerScale 1 1 1 s depth radius*x^(nativeMarkerMaxPower depth radius) := by
  let m := nativeMarkerMaxPower depth radius
  let A := fun i : Fin 14=>nativeMarkerScaleTerms 1 1 1 s depth radius i
  have hxm : 0≤x^m := by positivity
  have hm : 2≤m := le_max_left _ _
  have hd : depth+1≤m := (le_max_left _ _).trans (le_max_right _ _)
  have hr : radius+1≤m := (le_max_right _ _).trans (le_max_right _ _)
  have hP1 : x≤x^m := by
    have hh := pow_le_pow_right₀ hx (show 1≤m by omega)
    rwa [pow_one] at hh
  have hP2 : x*x≤x^m := by
    rw [←pow_two]
    exact pow_le_pow_right₀ hx hm
  have hone : 1≤x^m := hx.trans hP1
  have hprod : B*C≤x*x := mul_le_mul hBx hCx hC (by linarith)
  have hB2 : B^2≤x^m := by rw [pow_two]; exact (mul_le_mul hBx hBx hB (by linarith)).trans hP2
  have hE2 : E^2≤x^m := by rw [pow_two]; exact (mul_le_mul hEx hEx hE (by linarith)).trans hP2
  have hB1 : B+1≤2*x := by linarith
  have hBprod : B*(B+1)≤2*x^m := by
    have h := mul_le_mul hBx hB1 (by positivity) (by linarith : 0≤x)
    have ht := mul_le_mul_of_nonneg_left hP2 (show 0≤(2:ℝ) by norm_num)
    nlinarith only [h,ht]
  have hScore : 0≤oneOrdinalScoreFactor s := by unfold oneOrdinalScoreFactor; positivity
  have hDepth : 0≤nativeMarkerDepthConstant s := by unfold nativeMarkerDepthConstant; positivity
  have hShape (k : ℕ) (hk : k+1≤m) : C*(C+2)^k≤(3:ℝ)^k*x^m := by
    have hm' := pow_le_pow_right₀ hx hk
    have h := mul_le_mul hCx (pow_le_pow_left₀ (show 0≤C+2 by positivity)
      (show C+2≤3*x by linarith) k) (by positivity) (by linarith : 0≤x)
    apply h.trans
    rw [mul_pow]
    rw [pow_succ] at hm'
    have hp := mul_le_mul_of_nonneg_left hm' (show 0≤(3:ℝ)^k by positivity)
    nlinarith only [hp]
  unfold nativeMarkerScale
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  change nativeMarkerScaleTerms B C E s depth radius i≤A i*x^m
  fin_cases i
  · change (1:ℝ)≤1*x^m; rwa [one_mul]
  · change C≤1*x^m; rw [one_mul]; exact hCx.trans hP1
  · change (s:ℝ)+1≤((s:ℝ)+1)*x^m
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hone (show 0≤(s:ℝ)+1 by positivity)
  · change (2:ℝ)≤2*x^m
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hone (show 0≤(2:ℝ) by norm_num)
  · change 2*C*B≤2*1*1*x^m
    have h := mul_le_mul_of_nonneg_left (hprod.trans hP2) (show 0≤(2:ℝ) by norm_num)
    nlinarith only [h]
  · change 2*nativeMarkerDepthConstant s*B≤2*nativeMarkerDepthConstant s*1*x^m
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (hBx.trans hP1) (show 0≤2*nativeMarkerDepthConstant s by positivity)
  · change 4*B≤4*1*x^m
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (hBx.trans hP1) (show 0≤(4:ℝ) by norm_num)
  · change 4*B^2≤4*(1:ℝ)^2*x^m
    simpa only [one_pow,mul_one] using mul_le_mul_of_nonneg_left hB2 (show 0≤(4:ℝ) by norm_num)
  · change B+1≤(1+1)*x^m
    linarith only [hB1,hP1]
  · change oneOrdinalScoreFactor s*E≤oneOrdinalScoreFactor s*1*x^m
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (hEx.trans hP1) hScore
  · change 16*B*(B+1)*((2*s+1:ℕ):ℝ)+27+24*E+4*E^2≤
      (16*1*(1+1)*((2*s+1:ℕ):ℝ)+27+24*1+4*(1:ℝ)^2)*x^m
    have hB := mul_le_mul_of_nonneg_right hBprod (show 0≤16*((2*s+1:ℕ):ℝ) by positivity)
    have hE' := mul_le_mul_of_nonneg_left (hEx.trans hP1) (show 0≤(24:ℝ) by norm_num)
    have hE'' := mul_le_mul_of_nonneg_left hE2 (show 0≤(4:ℝ) by norm_num)
    nlinarith only [hB,hE',hE'',hone]
  · change 8*B+2≤(8*1+2)*x^m
    linarith only [hBx.trans hP1,hone]
  · change C*(C+2)^radius≤1*(1+2)^radius*x^m
    norm_num
    exact hShape radius hr
  · change C*(C+2)^depth≤1*(1+2)^depth*x^m
    norm_num
    exact hShape depth hd

theorem native_marker_tiny_powers (s depth radius : ℕ) (ε : ℝ) (hε : 0<ε) :
    ∃ a : ℝ,0<a ∧ ∀ᶠ n : ℕ in atTop,∀ B C E : ℝ,
      0≤B → 0≤C → 0≤E →
      B≤(n:ℝ)^a → C≤(n:ℝ)^a → E≤(n:ℝ)^a →
      100*(nativeMarkerScale B C E s depth radius)^4≤(n:ℝ)^ε := by
  let m := nativeMarkerMaxPower depth radius
  let k := nativeMarkerScale 1 1 1 s depth radius
  have hm : 0<(m:ℝ) := by
    have h : 2≤m := le_max_left _ _
    exact_mod_cast (show 0<m by omega)
  let a := ε/(8*(m:ℝ))
  have ha : 0<a := div_pos hε (by positivity)
  have hCut := eventual_const_rpow_absorption (c:=100*k^4) (show ε/2<ε by linarith)
  refine ⟨a,ha,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℕ),hCut] with n hn hCut
  intro B C E hB hC hE hBx hCx hEx
  have hn1 : (1:ℝ)≤n := by exact_mod_cast hn
  have hn0 := zero_lt_one.trans_le hn1
  have hx : 1≤(n:ℝ)^a := Real.one_le_rpow hn1 ha.le
  have h := native_marker_scale_dilate B C E ((n:ℝ)^a) s depth radius hx hB hC hE hBx hCx hEx
  have hH : 0≤nativeMarkerScale B C E s depth radius :=
    zero_le_one.trans (native_marker_scale_covers B C E s depth radius hB hC hE 0)
  have h' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hH h 4) (show 0≤(100:ℝ) by norm_num)
  apply h'.trans
  change 100*(k*((n:ℝ)^a)^m)^4≤_
  rw [mul_pow,←Real.rpow_mul_natCast hn0.le,←Real.rpow_mul_natCast hn0.le]
  have he : a*(m:ℝ)*(4:ℕ)=ε/2 := by
    dsimp only [a]
    push_cast
    field_simp [hm.ne']
    ring
  rw [he,←mul_assoc]
  exact hCut

#print axioms native_marker_tiny_powers
end
end JSP960.CriticalQuery.FixedSample
