module

public import CriticalQueryActualLateNativeDensityCalibrationTV
public import CriticalQueryActualLateNativeNominalAdjacency
public import CriticalQueryActualLateNativeVetoPower
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Filter Reference JSP960.TerminalDegreeAdaptive JSP960.BookJointSurvival.Timeline
open scoped Topology
noncomputable section

theorem native_sparse_tf_veto_positive
    (r : ℕ) (p R : ℝ) (hp : 0<p) (hp1 : p<1) (hR : 3≤R)
    (hr : (r:ℝ)≤2*R) (hpU : p≤2/R) (hLarge : 3072/R≤Real.exp (-128)/2) :
    Real.exp (-128)/2≤eventProb (bitField (E:=Finset (Fin r)) p hp.le hp1.le)
      (erTriangleFree (univ : Finset (Fin r))) := by
  have h := (abs_le.mp (er_triangle_free_product_approx (univ : Finset (Fin r)) p hp.le hp1.le)).1
  simp only [Finset.card_univ,Fintype.card_fin] at h
  obtain ⟨hc,_,hE,_,_⟩ := native_reference_veto_raw_scales R p r 0 hR hp.le hpU hr
  linarith only [h,hc,hE,hLarge]

def nativeNominalQ (n : ℕ) : ℝ := nativeDegreeScale n/((n:ℝ)-1)

theorem native_nominal_q_corridor (n : ℕ) (hn : 64≤n) :
    let R := √(n:ℝ)
    1/(2*R)≤nativeNominalQ n ∧ nativeNominalQ n≤1/2 := by
  let N := (n:ℝ)
  let R := √N
  let S := nativeDegreeScale n
  let q := nativeNominalQ n
  have hN : (64:ℝ)≤N := by change (64:ℝ)≤(n:ℝ); exact_mod_cast hn
  have hN0 : 0<N := by linarith
  have hN1 : 0<N-1 := by linarith
  have hR0 : 0<R := Real.sqrt_pos.mpr hN0
  have hR2 : R^2=N := Real.sq_sqrt hN0.le
  have hR8 : 8≤R := by
    apply (sq_le_sq₀ (by norm_num) hR0.le).mp
    rw [hR2]
    norm_num
    exact hN
  have hS0 : 0≤S := Real.sqrt_nonneg _
  have hS2 : S^2=N/2 := Real.sq_sqrt (by positivity)
  have hSlo : R/2≤S := by
    apply (sq_le_sq₀ (by positivity) hS0).mp
    rw [div_pow,hR2,hS2]
    linarith
  have hShi : S≤R := by
    apply (sq_le_sq₀ hS0 hR0.le).mp
    rw [hS2,hR2]
    linarith
  change 1/(2*R)≤S/(N-1) ∧ S/(N-1)≤1/2
  constructor
  · apply (div_le_div_iff₀ (by positivity) hN1).mpr
    have h := mul_le_mul_of_nonneg_right hSlo (show 0≤2*R by positivity)
    nlinarith only [hR2,h]
  · apply (div_le_iff₀ hN1).mpr
    nlinarith only [hShi,hR2,hR8,sq_nonneg (R-2)]

set_option maxHeartbeats 1500000 in
theorem native_nominal_rate_graph_scale
    (n : ℕ) (r : ℕ) (D : ℝ) (hn : 64≤n) (hr : (r:ℝ)≤2*√(n:ℝ)) :
    let p := D/((n:ℝ)-1)
    let q := nativeNominalQ n
    √((r.choose 2:ℝ)*(p-q)^2/(q*(1-q)))≤
      8*|D-nativeDegreeScale n|/(n:ℝ)^(1/4:ℝ) := by
  let N := (n:ℝ)
  let R := √N
  let S := nativeDegreeScale n
  let d := D-S
  let p := D/(N-1)
  let q := nativeNominalQ n
  have hN : (64:ℝ)≤N := by change (64:ℝ)≤(n:ℝ); exact_mod_cast hn
  have hN0 : 0<N := by linarith
  have hN1 : 0<N-1 := by linarith
  have hR0 : 0<R := Real.sqrt_pos.mpr hN0
  have hR2 : R^2=N := Real.sq_sqrt hN0.le
  obtain ⟨hQL,hQU⟩ := native_nominal_q_corridor n hn
  change 1/(2*R)≤q at hQL
  change q≤1/2 at hQU
  have hQ0 : 0<q := (by positivity : 0<1/(2*R)).trans_le hQL
  have hq : 1/(4*R)≤q*(1-q) := by
    have h := mul_le_mul hQL (show (1:ℝ)/2≤1-q by linarith) (by norm_num) hQ0.le
    convert h using 1; ring
  have hDiv : |p-q|≤2*|d|/N := by
    have heq : p-q=d/(N-1) := by unfold p q nativeNominalQ d S N; ring
    rw [heq,abs_div,abs_of_pos hN1]
    have h := div_le_div_of_nonneg_left (abs_nonneg d) (half_pos hN0) (show N/2≤N-1 by linarith)
    convert h using 1; ring
  have hChoose : (r.choose 2:ℝ)≤(2*R)^2 := by
    have hm : (r.choose 2:ℝ)≤(r:ℝ)^2 := by exact_mod_cast Nat.choose_le_pow r 2
    exact hm.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hr 2)
  have hSq : (p-q)^2≤(2*|d|/N)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hDiv 2
  have hR4 : √R=(n:ℝ)^(1/4:ℝ) := by
    unfold R N
    rw [Real.sqrt_eq_rpow,native_sqrt_power_to_population]
    norm_num
  change √((r.choose 2:ℝ)*(p-q)^2/(q*(1-q)))≤8*|d|/(n:ℝ)^(1/4:ℝ)
  rw [←hR4]
  have hPos : 0<1/(4*R) := by positivity
  have hd : (r.choose 2:ℝ)*(p-q)^2/(q*(1-q))≤64*d^2/R := by
    calc
      _ ≤ (2*R)^2*(2*|d|/N)^2/(1/(4*R)) := by
        refine (div_le_div_of_nonneg_right (mul_le_mul hChoose hSq (sq_nonneg _) (sq_nonneg _))
          (hPos.le.trans hq)).trans ?_
        exact div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hPos hq
      _ = _ := by
        rw [div_pow,mul_pow,mul_pow,sq_abs,←hR2]
        field_simp [hR0.ne']; ring
  apply (Real.sqrt_le_sqrt hd).trans_eq
  apply Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity) |>.mpr
  rw [div_pow,mul_pow,sq_abs,Real.sq_sqrt hR0.le]
  ring

theorem native_tf_host_to_nominal_density_tv
    (n r : ℕ) (D : ℝ) (hn : 64≤n) (hr : (r:ℝ)≤2*√(n:ℝ))
    (hp : 0<D/((n:ℝ)-1)) (hp1 : D/((n:ℝ)-1)<1)
    (hpU : D/((n:ℝ)-1)≤2/√(n:ℝ))
    (hLarge : 3072/√(n:ℝ)≤Real.exp (-128)/2) :
    let p := D/((n:ℝ)-1)
    let q := nativeNominalQ n
    ∃ hq : 0<q,∃ hq1 : q<1,
      EventTVBound (nativeERResidualOrdinalLaw r p hp hp1).mass
        (nativeERResidualOrdinalLaw r q hq hq1).mass
        (32*Real.exp 128*|D-nativeDegreeScale n|/(n:ℝ)^(1/4:ℝ)) := by
  dsimp only
  obtain ⟨hqL,hqU⟩ := native_nominal_q_corridor n hn
  let R := √(n:ℝ)
  have hn64 : (64:ℝ)≤n := by exact_mod_cast hn
  have hR0 : 0<R := Real.sqrt_pos.mpr (by linarith)
  have hR : 3≤R := by
    apply (sq_le_sq₀ (by norm_num) hR0.le).mp
    rw [Real.sq_sqrt (Nat.cast_nonneg n)]
    linarith
  change 1/(2*R)≤nativeNominalQ n at hqL
  have hq := (by positivity : 0<1/(2*R)).trans_le hqL
  have hq1 := hqU.trans_lt (by norm_num : (1:ℝ)/2<1)
  refine ⟨hq,hq1,?_⟩
  let γ := Real.exp (-128)/2
  let p := D/((n:ℝ)-1)
  let q := nativeNominalQ n
  have hγ : 0<γ := by unfold γ; positivity
  have hv := native_sparse_tf_veto_positive r p R hp hp1 hR hr hpU hLarge
  have hf := native_tf_reference_density_change_tv r p q γ hp hp1 hq hq1 hγ hv
  intro F
  refine (hf F).trans ?_
  have hS := native_nominal_rate_graph_scale n r D hn hr
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hS (show (0:ℝ)≤2 from by norm_num)) hγ.le).trans_eq
  unfold γ
  rw [Real.exp_neg,div_div_eq_mul_div]
  simp only [div_inv_eq_mul]
  ring

#print axioms native_nominal_rate_graph_scale
#print axioms native_tf_host_to_nominal_density_tv
end
end JSP960.CriticalQuery.FixedSample
