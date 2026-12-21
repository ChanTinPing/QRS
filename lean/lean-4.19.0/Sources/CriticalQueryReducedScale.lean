module

public import CriticalQueryCanonicalPopHsq
public import CriticalQueryJointActualError
public import CriticalQueryActualCoarseCaps
@[expose] public section

/-!
# A common quantitative regime for the true early marked comparison
R is the critical width scale. For a clean numerical certificate write
R=z^20 (z≥1). The host codegree, sample-degree cap and square-root log
allowance can each be at most z, and use bins of width at least z^15.
The empirical degree-square bill and relative regularity remain explicit
rather than being silently inferred from dimension bounds.
-/
namespace JSP960.CriticalQuery.FixedSample
noncomputable section

def criticalReducedBill (R B M Tail Early BinWidth reg d2 : ℝ) : ℝ :=
    1/R + B^4/R + B*M^3/R^2 + (M^3+B^3)/R +
    B^2/R^2 + M^2/R^4 +
    (B^2/R+B*Tail/R+reg)^2 +
    (reg+B/R)^2 +
    (B*Tail*R^(1/2:ℝ)+B^2+B*M)/BinWidth+reg +
    (B*Early)/R+d2

theorem critical_reduced_bill_nonneg (R B M Tail Early BinWidth reg d2 : ℝ)
    (hR : 0<R) (hB : 0≤B) (hM : 0≤M) (hT : 0≤Tail) (hE : 0≤Early)
    (hL : 0<BinWidth) (hr : 0≤reg) (hd : 0≤d2) :
    0≤criticalReducedBill R B M Tail Early BinWidth reg d2 := by
  unfold criticalReducedBill
  positivity

private theorem z_power_div_le (z : ℝ) (hz : 1≤z) (a b t : ℕ) (h : a+t≤b) :
    z^a/z^b≤1/z^t := by
  have h0 : 0<z := by linarith
  have hp : z^(a+t)≤z^b := pow_le_pow_right₀ hz h
  apply (div_le_div_iff₀ (pow_pos h0 _) (pow_pos h0 _)).mpr
  simpa only [pow_add,one_mul] using hp

set_option maxHeartbeats 1200000 in
theorem critical_reduced_bill_vanishes_at_signed_bin_scale
    (z B M Tail Early BinWidth reg d2 : ℝ) (hz : 1≤z)
    (hB0 : 0≤B) (hM0 : 0≤M) (hT0 : 0≤Tail) (hE0 : 0≤Early)
    (hB : B≤z) (hM : M≤z) (hT : Tail≤z) (hE : Early≤z) (hbin : z^15≤BinWidth)
    (hreg : 0≤reg) (hreg1 : reg≤1) :
    criticalReducedBill (z^20) B M Tail Early BinWidth reg d2 ≤ 26/z^3+7*reg+d2 := by
  have hz0 : 0<z := by linarith
  have hbP : 0<BinWidth := (pow_pos hz0 _).trans_le hbin
  have hpow : (z^20)^(1/2:ℝ)=z^10 := by
    rw [←Real.rpow_natCast_mul hz0.le]
    norm_num
    exact Real.rpow_natCast z 10
  unfold criticalReducedBill
  rw [hpow]
  have h1 : 1/z^20≤1/z^3 := by
    simpa only [pow_zero] using z_power_div_le z hz 0 20 3 (by decide)
  have h2 : B^4/z^20≤1/z^3 :=
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ hB0 hB _) (by positivity)).trans
      (z_power_div_le z hz 4 20 3 (by decide))
  have h3 : B*M^3/(z^20)^2≤1/z^3 := by
    calc
      _ ≤ z^4/z^40 := by
        rw [←pow_mul]
        apply div_le_div_of_nonneg_right _ (by positivity)
        simpa only [pow_succ',Nat.reduceAdd] using
          mul_le_mul hB (pow_le_pow_left₀ hM0 hM 3) (by positivity) (by positivity)
      _ ≤ _ := z_power_div_le z hz 4 40 3 (by decide)
  have h4 : (M^3+B^3)/z^20≤2/z^3 := by
    rw [add_div]
    have h4a : M^3/z^20≤1/z^3 :=
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ hM0 hM _) (by positivity)).trans
        (z_power_div_le z hz 3 20 3 (by decide))
    have h4b : B^3/z^20≤1/z^3 :=
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ hB0 hB _) (by positivity)).trans
        (z_power_div_le z hz 3 20 3 (by decide))
    exact (add_le_add h4a h4b).trans_eq (by ring)
  have h5 : B^2/(z^20)^2≤1/z^3 := by
    rw [←pow_mul]
    exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ hB0 hB _) (by positivity)).trans
      (z_power_div_le z hz 2 40 3 (by decide))
  have h6 : M^2/(z^20)^4≤1/z^3 := by
    rw [←pow_mul]
    exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ hM0 hM _) (by positivity)).trans
      (z_power_div_le z hz 2 80 3 (by decide))
  have hSmall (x : ℝ) (h0 : 0≤x) (hx : x≤1/z^3) : x^2≤1/z^3 := by
    have hh : 1/z^3≤1 := (div_le_one (pow_pos hz0 3)).mpr (one_le_pow₀ hz)
    nlinarith [mul_nonneg h0 (show 0≤1-x by linarith)]
  have hg1 : B^2/z^20≤1/z^3 :=
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ hB0 hB _) (by positivity)).trans
      (z_power_div_le z hz 2 20 3 (by decide))
  have hg2 : B*Tail/z^20≤1/z^3 :=
    (div_le_div_of_nonneg_right (by simpa only [pow_two] using mul_le_mul hB hT hT0 hz0.le)
      (by positivity)).trans (z_power_div_le z hz 2 20 3 (by decide))
  have hg3 : B/z^20≤1/z^3 := by
    simpa only [pow_one] using
      (div_le_div_of_nonneg_right hB (show 0≤z^20 by positivity)).trans
        (show z/z^20≤1/z^3 from by simpa only [pow_one] using z_power_div_le z hz 1 20 3 (by decide))
  have h7 : (B^2/z^20+B*Tail/z^20+reg)^2≤6/z^3+3*reg := by
    let s := B^2/z^20
    let t := B*Tail/z^20
    calc
      _ ≤ 3*(s^2+t^2+reg^2) := by
        change (s+t+reg)^2≤_
        nlinarith [sq_nonneg (s-t),sq_nonneg (s-reg),sq_nonneg (t-reg)]
      _ ≤ 3*(1/z^3+1/z^3+reg) := by
        exact mul_le_mul_of_nonneg_left
          (add_le_add (add_le_add (hSmall s (by dsimp [s]; positivity) hg1)
            (hSmall t (by dsimp [t]; positivity) hg2))
            (by nlinarith [mul_nonneg hreg (show 0≤1-reg by linarith)])) (by norm_num)
      _ = _ := by ring
  have h8 : (reg+B/z^20)^2≤2/z^3+2*reg := by
    let s := B/z^20
    calc
      _ ≤ 2*(s^2+reg^2) := by
        change (reg+s)^2≤_
        nlinarith [sq_nonneg (reg-s)]
      _ ≤ 2*(1/z^3+reg) := by
        exact mul_le_mul_of_nonneg_left
          (add_le_add (hSmall s (by dsimp [s]; positivity) hg3)
             (by nlinarith [mul_nonneg hreg (show 0≤1-reg by linarith)])) (by norm_num)
      _ = _ := by ring
  have h9a : B*Tail*z^10/BinWidth≤1/z^3 := by
    calc
      _ ≤ z^12/z^15 := by
        apply div_le_div₀ (by positivity) _ (by positivity) hbin
        have hBT := mul_le_mul hB hT hT0 hz0.le
        have he : z^12=(z*z)*z^10 := by ring
        rw [he]
        exact mul_le_mul_of_nonneg_right hBT (by positivity)
      _ ≤ _ := z_power_div_le z hz 12 15 3 (by decide)
  have h9b : B^2/BinWidth≤1/z^3 :=
    (div_le_div₀ (by positivity) (pow_le_pow_left₀ hB0 hB _) (by positivity) hbin).trans
      (z_power_div_le z hz 2 15 3 (by decide))
  have h9c : B*M/BinWidth≤1/z^3 :=
    (div_le_div₀ (by positivity) (by simpa only [pow_two] using mul_le_mul hB hM hM0 hz0.le)
      (by positivity) hbin).trans (z_power_div_le z hz 2 15 3 (by decide))
  have h10 : B*Early/z^20≤1/z^3 :=
    (div_le_div_of_nonneg_right (by simpa only [pow_two] using mul_le_mul hB hE hE0 hz0.le)
      (by positivity)).trans (z_power_div_le z hz 2 20 3 (by decide))
  rw [add_div (B*Tail*z^10+B^2),add_div (B*Tail*z^10)]
  have hn : 0≤1/z^3 := by positivity
  simp only [div_eq_mul_inv,one_mul] at h1 h2 h3 h4 h5 h6 h7 h8 h9a h9b h9c h10 hn ⊢
  linarith only [h1,h2,h3,h4,h5,h6,h7,h8,h9a,h9b,h9c,h10,hn,hreg]

#print axioms critical_reduced_bill_vanishes_at_signed_bin_scale
end
end JSP960.CriticalQuery.FixedSample
