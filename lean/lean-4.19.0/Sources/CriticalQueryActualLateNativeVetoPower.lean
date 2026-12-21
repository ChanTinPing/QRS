module

public import CriticalQueryActualLateExactPrefixTF
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset
noncomputable section

set_option linter.unnecessarySeqFocus false in
theorem native_reference_veto_raw_scales
    (R q : ℝ) (r K : ℕ) (hR : 3≤R) (hq : 0≤q) (hQ : q≤2/R)
    (hr : (r:ℝ)≤2*R) :
    let c := (1-q^3)^r.choose 3
    let E := (r.choose 3:ℝ)*(3*(r:ℝ))*(q^5+q^6)
    let D := q^3*((K:ℝ)*(1+r*q))*(r.choose 2:ℝ)
    Real.exp (-128)≤c ∧ 0≤E ∧ E≤3072/R ∧ 0≤D ∧ D≤160*(K:ℝ)/R := by
  dsimp only
  let c := (1-q^3)^r.choose 3
  let E := (r.choose 3:ℝ)*(3*(r:ℝ))*(q^5+q^6)
  let D := q^3*((K:ℝ)*(1+r*q))*(r.choose 2:ℝ)
  have hR0 : 0<R := by linarith
  have hr0 : (0:ℝ)≤r := by positivity
  have hR2 : 0≤2/R := by positivity
  have hq1 : q≤1 := hQ.trans ((div_le_one hR0).mpr (by linarith))
  have hq2 : q≤(2/3:ℝ) := hQ.trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hR)
  have hx : q^3≤1/2 := by
    have hh := pow_le_pow_left₀ hq hq2 3
    norm_num at hh
    linarith
  have hx0 : 0≤q^3 := pow_nonneg hq 3
  have hBase : 0<1-q^3 := by linarith
  have hSq (j : ℕ) : (r.choose j:ℝ)≤(r:ℝ)^j := by exact_mod_cast Nat.choose_le_pow r j
  have hPow (j : ℕ) : (r.choose j:ℝ)≤(2*R)^j := (hSq j).trans (pow_le_pow_left₀ hr0 hr j)
  have hqPow (j : ℕ) : q^j≤(2/R)^j := pow_le_pow_left₀ hq hQ j
  have hLog : -2*q^3≤Real.log (1-q^3) := by
    refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos hBase)
    have hh : 1/(1-q^3)≤1+2*q^3 := by
      apply (div_le_iff₀ hBase).mpr
      nlinarith only [mul_nonneg hx0 (show 0≤1-2*q^3 by linarith)]
    rw [inv_eq_one_div]
    linarith only [hh]
  have hTri : (r.choose 3:ℝ)*q^3≤64 := by
    have h := mul_le_mul (hPow 3) (hqPow 3) hx0 (by positivity : 0≤(2*R)^3)
    exact h.trans_eq (by field_simp [hR0.ne']; ring)
  have hDen : Real.exp (-128)≤c := by
    have hc : 0<c := pow_pos hBase _
    rw [←Real.exp_log hc,Real.exp_le_exp]
    unfold c
    rw [Real.log_pow]
    have hh := mul_le_mul_of_nonneg_left hLog (Nat.cast_nonneg (r.choose 3))
    nlinarith only [hh,hTri]
  have hq56 : q^5+q^6≤2*(2/R)^5 := by
    have hu := pow_nonneg hq 5
    have h := mul_le_mul_of_nonneg_left hq1 hu
    rw [←pow_succ,mul_one] at h
    change q^6≤q^5 at h
    linarith only [h,hqPow 5]
  have hE : E≤3072/R := by
    unfold E
    have h1 := mul_le_mul (hPow 3) (mul_le_mul_of_nonneg_left hr (by norm_num : (0:ℝ)≤3))
      (by positivity : 0≤3*(r:ℝ)) (by positivity : 0≤(2*R)^3)
    have h := mul_le_mul h1 hq56 (by positivity : 0≤q^5+q^6) (by positivity)
    exact h.trans_eq (by field_simp [hR0.ne']; ring)
  have hRQ : (r:ℝ)*q≤4 := by
    have h := mul_le_mul hr hQ hq (by positivity : (0:ℝ)≤2*R)
    exact h.trans_eq (by field_simp [hR0.ne'] <;> ring)
  have hD : D≤160*(K:ℝ)/R := by
    unfold D
    have h1 := mul_le_mul_of_nonneg_left (show 1+(r:ℝ)*q≤5 by linarith) (Nat.cast_nonneg K)
    have h2 := mul_le_mul (hqPow 3) h1 (by positivity : 0≤(K:ℝ)*(1+r*q)) (by positivity : 0≤(2/R)^3)
    have h := mul_le_mul h2 (hPow 2) (Nat.cast_nonneg _) (by positivity)
    exact h.trans_eq (by field_simp [hR0.ne'] <;> ring)
  exact ⟨hDen,by positivity,hE,by positivity,hD⟩

set_option maxHeartbeats 1500000 in
theorem native_reference_graph_veto_power
    (R q a : ℝ) (r K : ℕ) (hR : 3≤R) (hq : 0≤q) (hQ : q≤2/R)
    (hr : (r:ℝ)≤2*R) (ha : 0≤a) (hK : (K:ℝ)≤R^a)
    (hLarge : 6464*R^(a-1)≤Real.exp (-128)) :
    let c := (1-q^3)^r.choose 3
    let E := (r.choose 3:ℝ)*(3*(r:ℝ))*(q^5+q^6)
    let D := q^3*((K:ℝ)*(1+r*q))*(r.choose 2:ℝ)
    E+D<c ∧ exactGraphVetoBudget r K q≤6784*Real.exp 128*R^(a-1) := by
  dsimp only
  let c := (1-q^3)^r.choose 3
  let E := (r.choose 3:ℝ)*(3*(r:ℝ))*(q^5+q^6)
  let D := q^3*((K:ℝ)*(1+r*q))*(r.choose 2:ℝ)
  let t := Real.exp (-128)
  have ht0 : 0<t := Real.exp_pos _
  have hR0 : 0<R := by linarith
  have hR1 : 1≤R := by linarith
  obtain ⟨hc,hE0,hE,hD0,hD⟩ := native_reference_veto_raw_scales R q r K hR hq hQ hr
  change t≤c at hc
  change 0≤E at hE0
  change E≤3072/R at hE
  change 0≤D at hD0
  change D≤160*(K:ℝ)/R at hD
  have hE' : E≤3072*R^(a-1) := by
    rw [show 3072/R=3072*R^(-1:ℝ) by rw [Real.rpow_neg hR0.le,Real.rpow_one]; ring] at hE
    exact hE.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hR1 (by linarith)) (by norm_num))
  have hD' : D≤160*R^(a-1) := by
    have hh := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hK (by norm_num : (0:ℝ)≤160)) hR0.le
    rw [Real.rpow_sub hR0,Real.rpow_one]
    exact hD.trans (hh.trans_eq (by ring))
  have hLarge' : 6464*R^(a-1)≤t := hLarge
  have hGap : t/2≤c-(E+D) := by linarith only [hc,hE',hD',hLarge']
  have hGap1 : t/2≤c-E := by linarith only [hGap,hD0]
  change E+D<c ∧ _
  refine ⟨by linarith only [hGap,ht0],?_⟩
  change D/(c-E)+(E+D)/(c-(E+D))≤_
  have h1 := div_le_div_of_nonneg_left hD0 (half_pos ht0) hGap1
  have h2 := div_le_div_of_nonneg_left (add_nonneg hE0 hD0) (half_pos ht0) hGap
  have h3 := add_le_add h1 h2
  have h4 : D/(t/2)+(E+D)/(t/2)≤6784*R^(a-1)/t := by
    rw [←add_div]
    have h := div_le_div_of_nonneg_right (show D+(E+D)≤3392*R^(a-1) by linarith only [hE',hD']) (half_pos ht0).le
    exact h.trans_eq (by ring)
  apply h3.trans (h4.trans_eq ?_)
  unfold t
  rw [Real.exp_neg,div_inv_eq_mul]
  ring

#print axioms native_reference_graph_veto_power
end
end JSP960.CriticalQuery.FixedSample
