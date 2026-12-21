module

public import BookPrivateCavitySameMReservoirParityLimit
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.Reservoir
open scoped BigOperators Topology
open Filter

theorem scaled_entropy_of_powers (N : ℕ→ℕ) (b x y z : ℕ→ℝ)
    (hN : ∀ n,2≤N n) (hNinf : Tendsto (fun n => (N n:ℝ)) atTop atTop)
    (hb : ∀ n,0≤b n ∧ b n≤(N n:ℝ))
    (hPos : ∀ n,0≤x n ∧ 0≤y n ∧ 0≤z n)
    (hRare : ∀ᶠ n in atTop,x n≤1/(N n:ℝ)^4 ∧ y n≤1/(N n:ℝ)^4 ∧ z n≤1/(N n:ℝ)^4) :
    Tendsto (fun n => b n *
      (2*((1+x n)^N n-1)+2*z n*(1+y n)^N n)) atTop (𝓝 0) := by
  have hTop : Tendsto (fun n => 5/(N n:ℝ)) atTop (𝓝 0) := hNinf.const_div_atTop 5
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hTop
  · exact Eventually.of_forall fun n => by
      have hp := (hPos n).1
      have h1 : 0≤(1+x n)^N n-1 := sub_nonneg.mpr (one_le_pow₀ (by linarith) (n:=N n))
      have h2 : 0≤2*z n*(1+y n)^N n := mul_nonneg (by linarith [(hPos n).2.2])
        (pow_nonneg (by linarith [(hPos n).2.1]) _)
      exact mul_nonneg (hb n).1 (add_nonneg (by linarith) h2)
  · filter_upwards [hRare] with n ht
    let m : ℝ := N n
    have hm : 2≤m := by dsimp [m]; exact_mod_cast hN n
    have hm₀ : 0<m := by linarith
    change x n≤1/m^4 ∧ y n≤1/m^4 ∧ z n≤1/m^4 at ht
    obtain ⟨hX,hY,hZ⟩ := ht
    have hm3 : 8≤m^3 := by
      have h := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) hm 3
      norm_num at h
      exact h
    have hmE : m*(1/m^4)=1/m^3 := by field_simp [hm₀.ne']; ring
    have hSmallX : m*x n≤1/2 := by
      have h := mul_le_mul_of_nonneg_left hX hm₀.le
      rw [hmE] at h
      exact h.trans ((div_le_iff₀ (pow_pos hm₀ _)).mpr (by linarith))
    have hSmallY : m*y n≤1/2 := by
      have h := mul_le_mul_of_nonneg_left hY hm₀.le
      rw [hmE] at h
      exact h.trans ((div_le_iff₀ (pow_pos hm₀ _)).mpr (by linarith))
    have hx := small_product_exp_bound (x n) (hPos n).1 (N n) hSmallX
    have hy := small_product_exp_bound (y n) (hPos n).2.1 (N n) hSmallY
    have hy' : (1+y n)^N n≤2 := by change m*y n≤1/2 at hSmallY; change _≤2*m*y n at hy; linarith
    have hZ0 := (hPos n).2.2
    have hItem : 2*((1+x n)^N n-1)+2*z n*(1+y n)^N n≤4*m*x n+4*z n := by
      change _≤2*m*x n at hx
      nlinarith only [hx,mul_le_mul_of_nonneg_left hy' (show 0≤2*z n by linarith)]
    have hB := mul_le_mul_of_nonneg_left hItem (hb n).1
    have hWidth : b n*(4*m*x n+4*z n)≤m*(4*m*x n+4*z n) := by
      apply mul_le_mul_of_nonneg_right (hb n).2
      exact add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hm₀.le) (hPos n).1)
        (mul_nonneg (by norm_num) hZ0)
    apply hB.trans (hWidth.trans ?_)
    change m*(4*m*x n+4*z n)≤5/m
    apply (le_div_iff₀ hm₀).mpr
    have hx' := mul_le_mul_of_nonneg_left hX (show 0≤m^3 by positivity)
    have hz' := mul_le_mul_of_nonneg_left hZ (show 0≤m^2 by positivity)
    have he3 : m^3*(1/m^4)=1/m := by field_simp [hm₀.ne']; ring
    have he2 : m^2*(1/m^4)=1/m^2 := by field_simp [hm₀.ne']; ring
    rw [he3] at hx'
    rw [he2] at hz'
    have hm1 : 1/m≤1/2 := (div_le_iff₀ hm₀).mpr (by linarith)
    have hm2 : 1/m^2≤1/4 := (div_le_iff₀ (sq_pos_of_pos hm₀)).mpr (by nlinarith)
    nlinarith only [hx',hz',hm1,hm2]

end JSP960.BookPrivateCavity.SameM.Reservoir
