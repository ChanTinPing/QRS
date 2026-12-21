module

public import CriticalQueryActualLateNativeLogScale
public import CriticalQueryActualLateMissTransfer
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Filter Predictable Poissonization Reference JSP960.BookJointSurvival.Timeline
open scoped Topology
noncomputable section

/-- A launch time chosen inside the processed-vertex horizon. -/
def nativeLateStart (T : ℕ) : ℕ := T/4

set_option linter.unnecessarySeqFocus false in
set_option maxHeartbeats 1800000 in
theorem native_late_empty_window_arithmetic (a η : ℝ) (ha : (3/4:ℝ)≤a) (ha' : a<4/5)
    (_hη : 0≤η) (hη' : η≤1/1000) :
    ∀ᶠ n : ℕ in atTop,∀ r T : ℕ,∀ q δ : ℝ,
      let R := √(n:ℝ)
      R≤(r:ℝ) → (r:ℝ)≤2*R → R^a/2≤(T:ℝ) → (T:ℝ)≤R^a →
      1/(2*R)≤q → q≤2/R → 0≤δ → δ≤R^(-1/3+η) →
      let K := nativeLateStart T
      0<K ∧ 4*K≤T ∧ T≤r ∧ 0<r ∧ 1/2≤q*(r:ℝ) ∧ (r:ℝ)*q≤4 ∧
      4*δ≤q*(K:ℝ) ∧ q^3≤1/2 ∧ (4:ℝ)^5/(r:ℝ)≤Real.exp (-((4:ℝ)^3)/3)/2 ∧
      (2*Real.exp ((4:ℝ)^3/3)*(K:ℝ))*Real.exp (-((K:ℝ)^3/(64*(r:ℝ)^2)))≤
        2*Real.exp ((4:ℝ)^3/3)*R^a*Real.exp (-(R^(3*a-2)/1048576)) := by
  have hAbs := eventual_const_rpow_absorption (c:=128) (show (-1/3+η)/2<(a-1)/2 by linarith)
  have hAbsT := eventual_const_rpow_absorption (c:=16) (show 0<a/2 by linarith)
  have hConst := eventual_const_rpow_absorption (c:=2*(4:ℝ)^5/Real.exp (-((4:ℝ)^3)/3))
    (show (0:ℝ)<1/2 by norm_num)
  filter_upwards [hAbs,hAbsT,hConst,eventually_ge_atTop (9:ℕ)] with n hAbs hAbsT hConst hn
  intro r T q δ
  dsimp only
  intro hrL hrU hTlo hTup hqL hqU hδ hδU
  let R := √(n:ℝ)
  let K := nativeLateStart T
  have hn0 : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hR0 : 0<R := Real.sqrt_pos.mpr hn0
  have hR3 : 3≤R := by
    have h := Real.sqrt_le_sqrt (show (9:ℝ)≤n by exact_mod_cast hn)
    have h3 : √(9:ℝ)=3 := by convert Real.sqrt_sq (show 0≤(3:ℝ) by norm_num) using 1; norm_num
    rwa [h3] at h
  have hR1 : 1≤R := by linarith
  have hr0 : (0:ℝ)<r := hR0.trans_le hrL
  have hr' : 0<r := by exact_mod_cast hr0
  have hq0 : 0<q := (by positivity : 0<1/(2*R)).trans_le hqL
  have haR : (T:ℝ)≤R := hTup.trans ((Real.rpow_le_rpow_of_exponent_le hR1 (by linarith : a≤1)).trans_eq (Real.rpow_one R))
  have hTr : T≤r := by exact_mod_cast haR.trans hrL
  have hKlen : 4*K≤T := by unfold K nativeLateStart; omega
  have hTdiff : (T:ℝ)≤4*(K:ℝ)+3 := by
    exact_mod_cast (show T≤4*K+3 by unfold K nativeLateStart; omega)
  have hTL : 16≤R^a := by
    rw [native_sqrt_power_to_population]
    simpa only [Real.rpow_zero,mul_one] using hAbsT
  have hKL : R^a/16≤(K:ℝ) := by linarith only [hTdiff,hTL,hTlo]
  have hK0 : 0<K := by
    have h : (0:ℝ)<K := (div_pos (Real.rpow_pos_of_pos hR0 a) (by norm_num)).trans_le hKL
    exact_mod_cast h
  have hKUp : (K:ℝ)≤R^a := ((Nat.cast_le).mpr (show K≤T by omega)).trans hTup
  have hQlow : 1/2≤q*(r:ℝ) := by
    have h := mul_le_mul hqL hrL hR0.le hq0.le
    have he : 1/(2*R)*R=1/2 := by field_simp [hR0.ne']; ring
    rwa [he] at h
  have hQup : (r:ℝ)*q≤4 := by
    have h := mul_le_mul hrU hqU hq0.le (show 0≤2*R by positivity)
    exact h.trans_eq (by field_simp [hR0.ne'] <;> ring)
  have hQgate : q^3≤1/2 := by
    have h := pow_le_pow_left₀ hq0.le (hqU.trans
      (div_le_div_of_nonneg_left (show (0:ℝ)≤2 by norm_num) (by norm_num) hR3)) 3
    norm_num at h
    linarith
  have hδK : 4*δ≤q*(K:ℝ) := by
    have hA : 128*R^(-1/3+η)≤R^(a-1) := by
      rw [native_sqrt_power_to_population,native_sqrt_power_to_population]
      exact hAbs
    have hProd := mul_le_mul hqL hKL (show 0≤R^a/16 by positivity) hq0.le
    have hEq : 1/(2*R)*(R^a/16)=R^(a-1)/32 := by
      rw [Real.rpow_sub hR0,Real.rpow_one]
      ring
    rw [hEq] at hProd
    linarith only [hA,hProd,hδU]
  have hVetoRoom : (4:ℝ)^5/(r:ℝ)≤Real.exp (-((4:ℝ)^3)/3)/2 := by
    have hh := div_le_div_of_nonneg_left (show (0:ℝ)≤(4:ℝ)^5 by positivity) hR0 hrL
    have hC : 2*(4:ℝ)^5/Real.exp (-((4:ℝ)^3)/3)≤R := by
      change _≤√(n:ℝ)
      rw [Real.sqrt_eq_rpow]
      simpa only [Real.rpow_zero,mul_one] using hConst
    have hPos : 0<Real.exp (-((4:ℝ)^3)/3) := Real.exp_pos _
    have hM := (div_le_iff₀ hPos).mp hC
    refine hh.trans ((div_le_iff₀ hR0).mpr ?_)
    linarith only [hM]
  refine ⟨hK0,hKlen,hTr,hr',hQlow,hQup,hδK,hQgate,hVetoRoom,?_⟩
  have hTop := pow_le_pow_left₀ (show 0≤R^a/16 by positivity) hKL 3
  have hBot := pow_le_pow_left₀ hr0.le hrU 2
  have hRatio : R^(3*a-2)/1048576≤(K:ℝ)^3/(64*(r:ℝ)^2) := by
    have h := div_le_div_of_nonneg_left (show 0≤(R^a/16)^3 by positivity)
      (show 0<64*(r:ℝ)^2 by positivity) (mul_le_mul_of_nonneg_left hBot (by norm_num))
    have h' := h.trans (div_le_div_of_nonneg_right hTop (show 0≤64*(r:ℝ)^2 by positivity))
    apply le_trans (le_of_eq ?_) h'
    rw [Real.rpow_sub hR0,Real.rpow_two,div_pow,←Real.rpow_mul_natCast hR0.le]
    norm_num
    rw [mul_comm a 3]
    ring
  have hExp := Real.exp_monotone (neg_le_neg hRatio)
  have hMul := mul_le_mul hKUp hExp (Real.exp_nonneg _) (Real.rpow_nonneg hR0.le _)
  have h := mul_le_mul_of_nonneg_left hMul (show 0≤2*Real.exp ((4:ℝ)^3/3) by positivity)
  convert h using 1 <;> ring


set_option maxHeartbeats 1300000 in
theorem native_late_empty_miss_power_from_prefix (a η : ℝ)
    (ha : (3/4:ℝ)≤a) (ha' : a<4/5) (hη : 0≤η) (hη' : η≤1/1000) :
    ∀ᶠ n : ℕ in atTop,∀ r T W : ℕ, ∀ dR : Fin r,∀ q δ ζ : ℝ,
      ∀ hq : 0<q,∀ hq' : q<1,
      let R := √(n:ℝ)
      let S : Finset (Fin r) := univ
      let hS : S.card=r := by rw [card_univ,Fintype.card_fin]
      let P := bitField (E:=Finset (Fin r)) q hq.le hq'.le
      let f := fun x=>(refMacroCountPath S W T x,refMacroExactMarkPath S W T dR x)
      R≤(r:ℝ) → (r:ℝ)≤2*R → R^a/2≤(T:ℝ) → (T:ℝ)≤R^a → r≤W+2 →
      1/(2*R)≤q → q≤2/R → 0≤δ → δ≤R^(-1/3+η) → |(r:ℝ)*q-1|≤δ →
      ∀ A : FiniteLaw (CriticalExactPrefixTape W T r),
      EventTVBound A.mass (pushMass (criticalExactPrefixCast W T hS)
        (pushMass f (tiltedMass P (vetoWeight (erTriangleFree S))))) ζ →
      probability A (fun z=>firstLateEmpty (nativeLateStart T) T z.1=none)≤
        ζ+2*Real.exp ((4:ℝ)^3/3)*R^a*Real.exp (-(R^(3*a-2)/1048576)) := by
  filter_upwards [native_late_empty_window_arithmetic a η ha ha' hη hη'] with n hGeom
  intro r T W dR q δ ζ hq hq'
  dsimp only
  intro hrL hrU hTlo hTup hrW hqL hqU hδ hδU hCrit A hTV
  let S : Finset (Fin r) := univ
  let K := nativeLateStart T
  have hS : S.card=r := by rw [card_univ,Fintype.card_fin]
  obtain ⟨hK,hKT,hT,hR0,hQL,hQU,hδK,hQ3,hV,hTail⟩ := hGeom r T q δ hrL hrU
    hTlo hTup hqL hqU hδ hδU
  have hφ : q*(r:ℝ)≤1+δ := by
    have hp := (abs_le.mp hCrit).2
    linarith only [hp, show q*(r:ℝ)=(r:ℝ)*q by ring]
  have hU := actual_late_empty_miss_transferred S W K T r hS (by simpa only [hS] using hrW)
    (by simpa only [hS] using hT) hKT dR q δ 4 hq hq' hδ
    (by simpa only [hS] using hQL) (by simpa only [hS] using hφ) hδK
    (by simpa only [hS] using hR0) (by simpa only [hS] using hQU)
    hQ3 (by simpa only [hS] using hV) A ζ hTV
  rw [hS] at hU
  exact hU.trans (add_le_add_left hTail ζ)

#print axioms native_late_empty_window_arithmetic
#print axioms native_late_empty_miss_power_from_prefix
end
end JSP960.CriticalQuery.FixedSample
