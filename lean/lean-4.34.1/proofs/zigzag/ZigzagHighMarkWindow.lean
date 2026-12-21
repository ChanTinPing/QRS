module

public import ZigzagHighMarkCorrections
public import Response.Zigzag.Sum
@[expose] public section

/-! All residual high-side mark corrections vanish uniformly above
the one-third threshold. -/
open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

set_option maxHeartbeats 650000 in
theorem highMarkResidual_window {u x b : ℕ → ℕ} {β ρmax : ℕ → ℝ} {δ : ℝ}
    (hu : Tendsto u atTop atTop) (hx : OrderAt u (fun i => (x i:ℝ)) 1)
    (hb : OrderAt u (fun i => (b i:ℝ)) 0) (hβ : OrderAt u β (-δ))
    (hρ : OrderAt u ρmax (-1-δ)) (phase : 1/3 < δ) {ε : ℝ} (ep : 0 < ε) :
    ∀ᶠ i in atTop, ∀ (A : Finset (Finset (Fin (x i)))), (∀ U ∈ A, U.card = b i) →
      (∀ v, vertexOccupancy A v ≤ 2) → ∀ s : ℝ, 0 ≤ s → s ≤ β i →
      ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ ρmax i →
      |markMean (highTiltedMarkMass A (b i) (β i) s)
        (fun a => exp (highMarkResidual A (b i) (β i) ρ a))-1| ≤ ε := by
  let c (y : ℝ) (p : 0 < y) := OrderAt.fixed hu p
  let R (i : ℕ) := (4:ℝ)*b i
  let B (i : ℕ) := 32*β i*(b i:ℝ)^2
  let K (i : ℕ) := 8*(β i)^2*R i*(1+(b i:ℝ)*R i)
  let D (i : ℕ) := 4*(x i:ℝ)*R i*B i
  let U (i : ℕ) := 4*(x i:ℝ)*K i*B i
  let V (i : ℕ) := (x i:ℝ)*(K i)^2
  let Z (i : ℕ) := exp 1*(4*ρmax i)*((x i:ℝ)*(2*R i)^2)
  let E (i : ℕ) := 2*ρmax i*((x i:ℝ)*(R i)^2+2*(D i)^2)
  have hr : OrderAt u R 0 := by simpa only [R,add_zero] using (c 4 (by norm_num)).mul hb
  have hB : OrderAt u B (-δ) := by
    simpa only [B,zero_add,mul_zero,add_zero] using ((c 32 (by norm_num)).mul hβ).mul (hb.nat 2)
  have hK : OrderAt u K (2*(-δ)) := by
    have h := (((c 8 (by norm_num)).mul (hβ.nat 2)).mul hr).mul
      ((c 1 zero_lt_one).add (hb.mul hr) hu)
    simpa only [K,zero_add,add_zero,max_self,Nat.cast_ofNat] using h
  have hD : OrderAt u D (1-δ) := by
    simpa only [D,zero_add,add_zero,sub_eq_add_neg] using (((c 4 (by norm_num)).mul hx).mul hr).mul hB
  have tB := hB.zero hu (by linarith)
  have tU : Tendsto U atTop (𝓝 0) :=
    ((((c 4 (by norm_num)).mul hx).mul hK).mul hB).zero hu (by linarith)
  have tV : Tendsto V atTop (𝓝 0) := (hx.mul (hK.nat 2)).zero hu (by norm_num; linarith)
  have tZ : Tendsto Z atTop (𝓝 0) := by
    have h := ((c (exp 1) (exp_pos _)).mul ((c 4 (by norm_num)).mul hρ)).mul
      (hx.mul (((c 2 (by norm_num)).mul hr).nat 2))
    exact h.zero hu (by norm_num; linarith)
  have tE : Tendsto E atTop (𝓝 0) := by
    have h := ((c 2 (by norm_num)).mul hρ).mul ((hx.mul (hr.nat 2)).add ((c 2 (by norm_num)).mul (hD.nat 2)) hu)
    refine h.zero hu ?_
    norm_num
    rw [add_max,max_lt_iff]
    constructor <;> linarith
  have t1 := ((tU.const_mul 2).add (tV.const_mul 2)).exp
  have t2 := ((tZ.const_mul 2).div ((tendsto_const_nhds (x:=(1:ℝ))).sub tZ) (by norm_num : (1:ℝ)-0 ≠ 0)).const_add 1
  have t3 := tE.exp.mul t2
  have tFinal : Tendsto (fun i => U i+(exp (2*U i+2*V i)-1)+(exp (E i)*(1+2*Z i/(1-Z i))-1))
      atTop (𝓝 0) := by
    simpa only [← exp_eq_exp_ℝ,Pi.div_apply,mul_zero,add_zero,exp_zero,sub_zero,zero_div,mul_one,sub_self,zero_add] using
      (tU.add (t1.sub_const 1)).add (t3.sub_const 1)
  filter_upwards [hx.pos,hb.pos,hβ.pos,hρ.pos,tB.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num)),
    tZ.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num)),tFinal.eventually (gt_mem_nhds ep)] with
    i xp bp βp ρp Bs Zs err A size cap s sn sb ρ ρn up
  have x0 : 0 < x i := by exact_mod_cast xp
  have b0 : 0 < b i := by exact_mod_cast bp
  have Bn : 0 ≤ B i := by unfold B; positivity
  have kn : 0 ≤ K i := by unfold K R; positivity
  have rn : 0 ≤ R i := by unfold R; positivity
  have Zp : 0 ≤ Z i := by unfold Z R; positivity
  let ζ := exp 1*(4*ρ)*((x i:ℝ)*(2*R i)^2)
  have ζn : 0 ≤ ζ := by unfold ζ; positivity
  have ζl : ζ ≤ Z i := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left up (by norm_num)) (exp_pos _).le) (by positivity)
  have ζs : ζ < 1 := ζl.trans_lt Zs
  have H := highMarkResidual_error A x0 b0 size cap sn sb ρn
    (by simpa only [ζ,R,show 2*((4:ℝ)*b i)=8*b i by ring] using ζs)
  have X : 0 ≤ exp (2*B i)-1 := sub_nonneg.mpr (one_le_exp_iff.mpr (by positivity))
  have eB : exp (2*B i)-1 ≤ 4*B i := by
    have h2 : 0 ≤ 2*B i := mul_nonneg (by norm_num) Bn
    have e := abs_exp_sub_one_le (show |2*B i| ≤ 1 by rw [abs_of_nonneg h2]; linarith)
    rw [abs_of_nonneg X,abs_of_nonneg h2] at e
    linarith only [e]
  have uB : (x i:ℝ)*K i*(exp (2*B i)-1) ≤ U i := by
    exact (mul_le_mul_of_nonneg_left eB (mul_nonneg (Nat.cast_nonneg _) kn)).trans_eq (by unfold U; ring)
  have dB : (x i:ℝ)*R i*(exp (2*B i)-1) ≤ D i := by
    exact (mul_le_mul_of_nonneg_left eB (mul_nonneg (Nat.cast_nonneg _) rn)).trans_eq (by unfold D; ring)
  have Dn : 0 ≤ (x i:ℝ)*R i*(exp (2*B i)-1) := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) rn) X
  have elim : 2*ρ*((x i:ℝ)*(R i)^2+2*((x i:ℝ)*R i*(exp (2*B i)-1))^2) ≤ E i :=
    mul_le_mul (mul_le_mul_of_nonneg_left up (by norm_num)) (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ Dn dB _) (by norm_num))) (by positivity) (by positivity)
  have Zlim : 1+2*ζ/(1-ζ) ≤ 1+2*Z i/(1-Z i) := by
    refine add_le_add le_rfl (show 2*ζ/(1-ζ) ≤ 2*Z i/(1-Z i) from ?_)
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ζl (by norm_num)) (sub_nonneg.mpr ζs.le)).trans
      (div_le_div_of_nonneg_left (by positivity) (sub_pos.mpr Zs) (sub_le_sub_left ζl 1))
  have H' : |markMean (highTiltedMarkMass A (b i) (β i) s)
      (fun a => exp (highMarkResidual A (b i) (β i) ρ a))-1| ≤
      (x i:ℝ)*K i*(exp (2*B i)-1)+(exp (2*((x i:ℝ)*K i*(exp (2*B i)-1))+2*V i)-1)+
      (exp (2*ρ*((x i:ℝ)*(R i)^2+2*((x i:ℝ)*R i*(exp (2*B i)-1))^2))*(1+2*ζ/(1-ζ))-1) := H
  refine H'.trans (?_ : _ ≤ ε)
  refine (add_le_add (add_le_add uB (sub_le_sub_right (exp_le_exp.mpr (by linarith only [uB])) 1))
    (sub_le_sub_right (mul_le_mul (exp_le_exp.mpr elim) Zlim (by positivity) (exp_pos _).le) 1)).trans err.le

end Response.Zigzag.Replica.FibreRepair
