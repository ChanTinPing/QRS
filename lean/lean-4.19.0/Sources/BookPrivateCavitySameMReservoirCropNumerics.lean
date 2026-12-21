module

public import BookPrivateCavitySameMReservoirPhysicalGrowthParity
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM.Reservoir
open Classical Filter
open scoped Topology BigOperators

noncomputable def fixedCropSmall (n : ℝ) : Prop :=
  10≤n ∧ fixedMaskEpsilon n≤1/100 ∧
  4*Real.sqrt n≤fixedMaskQ n*n/40 ∧
  4*n≤(fixedMaskQ n)^2*n^2/320 ∧
  4*n≤fixedMaskQ n*n^2/200 ∧
  (fixedBlockedK n:ℝ)≤fixedMaskQ n*n^2/200 ∧
  2*Real.sqrt n+1≤fixedMaskQ n*n^(3/2:ℝ)/200 ∧
  (37/100:ℝ)*fixedMaskQ n*n^(3/2:ℝ)*(1+9*fixedMaskK n)≤
    (1/1000:ℝ)*fixedMaskQ n*n^2

theorem fixed_crop_small_eventual : ∀ᶠ n : ℝ in atTop, fixedCropSmall n := by
  have e₁ := (tendsto_rpow_neg_atTop (y:=(1/32:ℝ)) (by norm_num)).eventually_le_const
    (show (0:ℝ)<1/100 by norm_num)
  have e₂ := stretch_exp_absorbs_rpow (1/40) (9/16) (1/2) 4 (by norm_num) (by norm_num)
  have e₃ := stretch_exp_absorbs_rpow (1/320) (9/8) 1 4 (by norm_num) (by norm_num)
  have e₄ := stretch_exp_absorbs_rpow (1/200) (25/16) 1 4 (by norm_num) (by norm_num)
  have e₅ := stretch_exp_absorbs_rpow (1/200) (25/16) (19/16) 2 (by norm_num) (by norm_num)
  have e₆ := stretch_exp_absorbs_rpow (1/200) (17/16) (1/2) 3 (by norm_num) (by norm_num)
  have e₇ := stretch_exp_absorbs_rpow (1/1000) 2 (7/4) (703/100) (by norm_num) (by norm_num)
  filter_upwards [eventually_ge_atTop (10:ℝ),e₁,e₂,e₃,e₄,e₅,e₆,e₇] with n hn hε h₂ h₃ h₄ h₅ h₆ h₇
  have h0 : 0<n := by linarith
  have h1 : 1≤n := by linarith
  obtain ⟨hp₁,hp₂,hp₃,_,_,_,_⟩ := fixed_mask_power_identities n h0
  have hp₄ : fixedMaskQ n*n^(3/2:ℝ)=n^(17/16:ℝ) := by
    rw [fixedMaskQ,←Real.rpow_add h0]; norm_num
  have hn12 : 1≤n^(1/2:ℝ) := Real.one_le_rpow h1 (by norm_num)
  have hn19 : 1≤n^(19/16:ℝ) := Real.one_le_rpow h1 (by norm_num)
  have hn14 : 1≤n^(1/4:ℝ) := Real.one_le_rpow h1 (by norm_num)
  have hCeil₁ : (fixedBlockedK n:ℝ)≤2*n^(19/16:ℝ) := by
    have hh := Nat.ceil_lt_add_one (Real.rpow_nonneg h0.le (19/16:ℝ))
    unfold fixedBlockedK
    linarith
  have hCeil₂ : (fixedMaskK n:ℝ)≤2*n^(1/4:ℝ) := by
    have hh := Nat.ceil_lt_add_one (Real.rpow_nonneg h0.le (1/4:ℝ))
    unfold fixedMaskK
    linarith
  have hNum : (37/100:ℝ)*n^(3/2:ℝ)*(1+9*fixedMaskK n)≤(703/100:ℝ)*n^(7/4:ℝ) := by
    have hA : 1+(9:ℝ)*(fixedMaskK n:ℝ)≤19*n^(1/4:ℝ) := by linarith
    calc
      _ ≤ (37/100:ℝ)*n^(3/2:ℝ)*(19*n^(1/4:ℝ)) :=
        mul_le_mul_of_nonneg_left hA (by positivity)
      _ = _ := by
        rw [show (37/100:ℝ)*n^(3/2:ℝ)*(19*n^(1/4:ℝ))=(703/100:ℝ)*(n^(3/2:ℝ)*n^(1/4:ℝ)) by ring,
          ←Real.rpow_add h0]
        norm_num
  refine ⟨hn,by simpa only [fixedMaskEpsilon,neg_div] using hε,?_,?_,?_,?_,?_,?_⟩
  · rw [Real.sqrt_eq_rpow,hp₁]
    simpa only [one_div,mul_comm,div_eq_mul_inv,one_mul] using h₂
  · rw [hp₃]
    simpa only [Real.rpow_one,one_div,mul_comm,div_eq_mul_inv,one_mul] using h₃
  · rw [hp₂]
    simpa only [Real.rpow_one,one_div,mul_comm,div_eq_mul_inv,one_mul] using h₄
  · rw [hp₂]
    refine hCeil₁.trans ?_
    simpa only [one_div,mul_comm,div_eq_mul_inv,one_mul] using h₅
  · rw [Real.sqrt_eq_rpow,hp₄]
    refine (show 2*n^(1/2:ℝ)+1≤3*n^(1/2:ℝ) by linarith).trans ?_
    simpa only [one_div,mul_comm,div_eq_mul_inv,one_mul] using h₆
  · have hT := mul_le_mul_of_nonneg_left ((hNum.trans (by simpa only [Real.rpow_two] using h₇))) (Real.rpow_nonneg h0.le (-7/16))
    unfold fixedMaskQ
    nlinarith only [hT]

theorem numerical_row_budget_window (v e a b c j d : ℕ) (Q ε m scale : ℝ)
    (hQ : 0<Q) (he' : ε≤1/100) (hscale : 0≤scale)
    (hML : (35/100:ℝ)*scale≤m) (hMU : m≤(36/100:ℝ)*scale)
    (hRc : (1-ε)*Q*m≤v ∧ (v:ℝ)≤(1+ε)*Q*m)
    (ha : a≤d) (hb : b≤d) (hc : c≤d) (hj : j≤d) (hd : 2*(d:ℝ)+1≤Q*scale/200) :
    let M := e+v+a+b
    let w := M-c-j-e
    (33/100:ℝ)*Q*scale≤w ∧ ((w+1:ℕ):ℝ)≤(37/100:ℝ)*Q*scale := by
  dsimp only
  let M := e+v+a+b
  have hlo : (3465/10000:ℝ)*Q*scale≤(v:ℝ) := by
    have hm : 0≤m := by linarith
    have h1 := mul_le_mul_of_nonneg_right (show (99/100:ℝ)≤1-ε by linarith)
      (mul_nonneg hQ.le hm)
    have h2 := mul_le_mul_of_nonneg_left hML (show 0≤(99/100:ℝ)*Q by positivity)
    nlinarith only [h1,h2,hRc.1]
  have hhi : (v:ℝ)≤(3636/10000:ℝ)*Q*scale := by
    have hm : 0≤m := by linarith
    have h1 := mul_le_mul_of_nonneg_right (show 1+ε≤(101/100:ℝ) by linarith)
      (mul_nonneg hQ.le hm)
    have h2 := mul_le_mul_of_nonneg_left hMU (show 0≤(101/100:ℝ)*Q by positivity)
    nlinarith only [h1,h2,hRc.2]
  have hV : 2*d≤v := by
    have hh : 2*(d:ℝ)≤(v:ℝ) := by nlinarith [mul_nonneg hQ.le hscale]
    exact_mod_cast hh
  have hLoW : (v:ℝ)-2*d≤(M-c-j-e:ℕ) := by
    have hh : v≤(M-c-j-e:ℕ)+2*d := by dsimp [M]; omega
    have hhh : (v:ℝ)≤((M-c-j-e:ℕ):ℝ)+2*d := by exact_mod_cast hh
    linarith
  have hHiW : ((M-c-j-e:ℕ):ℝ)≤v+2*d := by
    have hh : (M-c-j-e:ℕ)≤v+2*d := by dsimp [M]; omega
    exact_mod_cast hh
  change (33/100:ℝ)*Q*scale≤((M-c-j-e:ℕ):ℝ) ∧ (((M-c-j-e:ℕ)+1:ℕ):ℝ)≤_
  push_cast
  constructor <;> nlinarith [mul_nonneg hQ.le hscale]

end JSP960.BookPrivateCavity.SameM.Reservoir

