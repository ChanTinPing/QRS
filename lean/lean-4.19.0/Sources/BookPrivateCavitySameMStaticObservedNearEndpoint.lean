module


public import BookPrivateCavitySameMStaticObservedNearRate
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open scoped BigOperators
open Reservoir Filter
open Topology

set_option maxHeartbeats 800000 in
theorem fixedShortCycle_mask_small (L : ℕ) :
    ∀ᶠ n : ℝ in atTop, ∀ j∈Finset.Icc 3 (2*L+2),
      (j:ℝ)*fixedMaskQ n+staticSharpMaskEnvelope n≤1/2 := by
  have hM : Tendsto (fun n : ℝ => fixedMaskQ n) atTop (𝓝 0) := by
    unfold fixedMaskQ
    simp only [neg_div]
    exact tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<7/16)
  have hE := staticSharpMaskEnvelope_superpoly 0
  simp only [Real.rpow_zero,one_mul] at hE
  have h := ((hM.const_mul ((2*L+2:ℕ):ℝ)).add hE)
  simp only [mul_zero,zero_add] at h
  filter_upwards [h.eventually_le_const (by norm_num : (0:ℝ)<1/2),eventually_ge_atTop (1:ℝ)] with n hn hOne
  intro j hj
  exact (add_le_add_right (mul_le_mul_of_nonneg_right
    (by exact_mod_cast (Finset.mem_Icc.mp hj).2) (Real.rpow_nonneg (by linarith) _)) _).trans hn

set_option maxHeartbeats 500000 in
theorem actualStatic_near_geometry_eventually
    {W : ℕ→Type*} [∀ i,Fintype (W i)] [∀ i,DecidableEq (W i)]
    (hInf : Tendsto (fun i=>(Fintype.card (W i):ℝ)) atTop atTop)
    (P : ∀ i,StaticParityGraphType (W i) ((Fintype.card (W i)+1)%2)→ℝ)
    (hP : ∀ i G,0≤P i G) (hMass : ∀ i,∑ G,P i G≤1)
    (kept : ∀ i,StaticParityGraphType (W i) ((Fintype.card (W i)+1)%2)→Bool)
    (L : ℕ) (hL : 3≤L)
    (hMain : ∀ i G,kept i G=true→StaticGlobalMainGate G)
    (hCode : ∀ i G,kept i G=true→∀ x y,x≠y →
      (Finset.univ.filter (fun z=>G.1 x z=true ∧ G.1 y z=true)).card≤tinyCodegreeCap (Fintype.card (W i)) L)
    (hShort : ∀ i G,kept i G=true → ordinaryShortCycleBad (Finset.Icc 3 (2*L+2))
      ((Fintype.card (W i):ℝ)^(1/16:ℝ)) (staticGlobalDegreeCap (Fintype.card (W i))) G=false) :
    ∃ C : ℝ,0≤C ∧ ∀ᶠ i in atTop,
      let n : ℝ := Fintype.card (W i)
      staticCommonGatedMoment (P i) (kept i) (fun G=>physicalNearDuplicates G.1 (physicalColorCenter G.1) L)/
        (n^2*Real.sqrt n) ≤C*n^(-3/8:ℝ) ∧
      staticCommonGatedMoment (P i) (kept i) (fun G=>physicalStaleChordCount G.1 L)/
        (n^2*Real.sqrt n) ≤C*n^(-3/8:ℝ) := by
  classical
  let R := Finset.Icc 3 (2*L+2)
  let C : ℝ := 4*(R.card:ℝ)*(4*(200*Real.exp 4))
  refine ⟨(2*(2*(L:ℝ)+2)*((L:ℝ)+1)^3)*C,by positivity,?_⟩
  have hCrop := actual_cropped_parity_all_exteriors_eventually hInf
  filter_upwards [hCrop,hInf.eventually_ge_atTop (20000:ℝ),hInf.eventually fixed_crop_small_eventual,
    hInf.eventually fixed_mask_small_eventual, hInf.eventually (fixedShortCycle_mask_small L)] with
    i hCrop hN hSmall hSharp hMask
  let n : ℝ := Fintype.card (W i)
  let d := staticGlobalDegreeCap n
  let r := ⌈(d:ℝ)^2/5⌉₊
  have hn : 20000≤Fintype.card (W i) := by exact_mod_cast hN
  have hN₀ : 0<n := by dsimp [n]; linarith
  obtain ⟨hd,hdLo,hdHi⟩ := staticGlobalDegreeCap_bounds n hN
  have hZ : pinActivityCap n≤1/4 := by
    unfold pinActivityCap
    apply (div_le_iff₀ (Real.sqrt_pos.mpr hN₀)).mpr
    have hh := Real.sqrt_le_sqrt (show (100:ℝ)≤n by exact le_trans (by norm_num) hN)
    rw [←show (10:ℝ)^2=100 by norm_num,Real.sqrt_sq_eq_abs,abs_of_nonneg (by norm_num)] at hh
    linarith only [hh]
  refine normalized_near_error_powers (P i) (hP i) (kept i) L hL n C (by linarith) (by positivity)
    (fun G hg => physicalColorCenter_le_one_of_global G (hMain i G hg) (by omega)) (hCode i) ?_
  refine (actualCommon_cycle_total_budget (Nat.mod_lt _ (by decide)) d r R (fun j hj => by
    have := (Finset.mem_Icc.mp hj).1; omega) (n^(1/16:ℝ)) (by positivity) (P i) (hP i) (hMass i) (kept i)
    (fun G u v hG _ => staticGlobalMainGate_actualHost G rfl hn hSmall (hMain i G hG) u v)
    ?_ hCrop hd hZ hdLo hdHi (by omega) hSharp hMask).trans ?_
  · intro G hG j hj
    exact le_of_not_gt (fun h=>of_decide_eq_false (hShort i G hG) ⟨j,hj,h⟩)
  · rw [Fintype.card_sum,Fintype.card_bool,Nat.cast_add,Nat.cast_ofNat]
    have hN₂ : (n+2)^2≤4*n^2 := by
      have he := pow_le_pow_left₀ (show 0≤n+2 by linarith) (show n+2≤2*n by linarith) 2
      nlinarith only [he]
    calc
      _ ≤ (4*n^2*(R.card:ℝ))*(4*(200*Real.exp 4)*n^(1/16:ℝ)) := by gcongr
      _ = _ := by rw [Real.rpow_add hN₀,Real.rpow_two]; dsimp [C]; ring

end JSP960.BookPrivateCavity.SameM

