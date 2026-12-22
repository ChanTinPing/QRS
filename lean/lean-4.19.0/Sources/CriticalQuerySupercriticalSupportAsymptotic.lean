module

public import CriticalQuerySupercriticalFiniteSupport
@[expose] public section

/-! Quenched negative result for fixed sampled mean degree past four.
This is the support-count threshold of the argument, not a claim of
model validity below four. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Filter Predictable Reference
open scoped Classical Topology
noncomputable section

set_option maxHeartbeats 4000000 in
theorem native_queried_supercritical_uniform_support_separation
    (a b ε : ℝ) (ha : 4<a) (hab : a≤b) (hε : 0<ε) :
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, n≤k^2 →
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (d : Fin n) (hk : k≤n)
        (q : ℝ) (hq : 0<q) (h1 : q<1),
        a≤(k:ℝ)*q → (k:ℝ)*q≤b →
        1-ε≤halfMassL1 (nativeHostHoleLabelledLaw G univ k
          (by simpa only [card_univ,Fintype.card_fin] using hk) d)
          (nativeERResidualLabelledLaw k q hq h1) := by
  let l : ℝ := (2+a/2)/2
  have hl : 2<l := by unfold l; linarith only [ha]
  have hal : l<a/2 := by unfold l; linarith only [ha]
  have hb : 1<b := by linarith only [ha,hab]
  let t := (a/(2*l)-1)/2
  have ht : 0<t := by
    have h := (lt_div_iff₀ (show 0<2*l by linarith only [hl])).mpr
      (show 1*(2*l)<a by linarith only [hal])
    unfold t
    linarith only [h]
  have hl₁ : l*(1+t)<a/2 := by
    have hl0 : l≠0 := ne_of_gt (by linarith only [hl])
    have htt : (2*l)*t=(a-2*l)/2 := by unfold t; field_simp [hl0]
    nlinarith only [hal,htt]
  have hl₂ : l<a/(2*(1+t)) := by
    apply (lt_div_iff₀ (show 0<2*(1+t) by linarith only [ht])).mpr
    linarith only [hl₁]
  let c := t*(a/(2*(1+t))-l)
  have hc : 0<c := mul_pos ht (sub_pos.mpr hl₂)
  let D := (2*Real.log b+1)/(l-2)
  have hD : 0<D := div_pos (by linarith only [Real.log_pos hb]) (by linarith only [hl])
  have hkR : Tendsto (fun k : ℕ=>(k:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hAs : Tendsto (fun k : ℕ=>Real.exp (-c*(k:ℝ)+(t*a/(2*(1+t))+t+2*b^3))) atTop (𝓝 0) := by
    apply Real.tendsto_exp_atBot.comp
    apply tendsto_atBot_add_const_right _ _
    exact hkR.const_mul_atTop_of_neg (show -c<0 by linarith only [hc])
  have hBs : Tendsto (fun k : ℕ=>Real.exp (-(k:ℝ)+2*b^3)) atTop (𝓝 0) := by
    apply Real.tendsto_exp_atBot.comp
    apply tendsto_atBot_add_const_right _ _
    simpa only [neg_one_mul] using hkR.const_mul_atTop_of_neg (show (-1:ℝ)<0 by norm_num)
  filter_upwards [eventually_ge_atTop (1:ℕ),hkR.eventually (eventually_ge_atTop (2*b)),
    hkR.eventually (eventually_ge_atTop (b/Real.exp (-D))),
    hAs.eventually (eventually_le_nhds (show 0<ε/2 by positivity)),
    hBs.eventually (eventually_le_nhds (show 0<ε/2 by positivity))]
    with k hk1 hkBig hkExp hAs hBs
  intro n hnk G _ d hk q hq h1 hqa hqb
  let L := ⌈l*(k:ℝ)⌉₊
  have hk0 : 0<(k:ℝ) := by exact_mod_cast hk1
  have hb0 : 0<b := by linarith only [hb]
  have hqHalf : q≤1/2 := by
    have h := (le_div_iff₀ hk0).mpr (show q*(k:ℝ)≤b by simpa only [mul_comm] using hqb)
    refine h.trans ((div_le_iff₀ hk0).mpr ?_)
    linarith only [hkBig]
  have hL : l*(k:ℝ)≤L := Nat.le_ceil _
  have hLU : (L:ℝ)≤l*(k:ℝ)+1 := (Nat.ceil_lt_add_one (show 0≤l*(k:ℝ) by positivity)).le
  have hLen : 2*k≤L := by
    have h := mul_le_mul_of_nonneg_right hl.le hk0.le
    exact_mod_cast h.trans hL
  have hCube : ((k:ℝ)*q)^3≤b^3 := pow_le_pow_left₀ (by positivity) hqb 3
  have h1t : 0<1+t := by linarith only [ht]
  have hEm : Real.exp (-t)-1≤-t/(1+t) := by
    rw [Real.exp_neg]
    have H := (inv_anti₀ h1t (by simpa only [add_comm] using Real.add_one_le_exp t))
    have hEq : (1+t)⁻¹-1=(-t)/(1+t) := by
      rw [inv_eq_one_div]
      field_simp [h1t.ne']
      ring
    exact (sub_le_sub_right H 1).trans_eq hEq
  have hMu : a*((k:ℝ)-1)/2≤(k.choose 2:ℝ)*q := by
    rw [Nat.cast_choose_two]
    have hK : 0≤(k:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast hk1)
    nlinarith only [mul_le_mul_of_nonneg_right hqa hK]
  have hTail : (k.choose 2:ℝ)*q*(Real.exp (-t)-1)+t*L+2*((k:ℝ)*q)^3≤
      -c*(k:ℝ)+(t*a/(2*(1+t))+t+2*b^3) := by
    have hT := mul_le_mul_of_nonneg_left hEm (show 0≤(k.choose 2:ℝ)*q by positivity)
    have hU := mul_le_mul_of_nonpos_right hMu (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le) h1t.le)
    have hL' := mul_le_mul_of_nonneg_left hLU ht.le
    have hAlg : (a*((k:ℝ)-1)/2)*((-t)/(1+t)) + t*(l*(k:ℝ)+1)+2*b^3=
        -c*(k:ℝ)+(t*a/(2*(1+t))+t+2*b^3) := by unfold c; field_simp [h1t.ne']; ring
    rw [←hAlg]
    linarith only [hT,hU,hL',hCube]
  have hqV : q≤Real.exp (-D) := by
    have hh := (div_le_iff₀ (Real.exp_pos (-D))).mp hkExp
    have hh' : q*(k:ℝ)≤Real.exp (-D)*(k:ℝ) := by
      rw [mul_comm q,mul_comm (Real.exp (-D))]
      exact hqb.trans hh
    exact le_of_mul_le_mul_right hh' hk0
  have hKLog : D*(l-2)=2*Real.log b+1 := by unfold D; field_simp [show l-2≠0 by linarith only [hl]]
  have hSL : (l-2)*(k:ℝ)≤((L-2*k:ℕ):ℝ) := by
    rw [Nat.cast_sub hLen,Nat.cast_mul,Nat.cast_ofNat]
    nlinarith only [hL]
  have hPow : (n:ℝ)^k*q^L≤Real.exp (-(k:ℝ)) := by
    have hnk' : (n:ℝ)≤(k:ℝ)^2 := by exact_mod_cast hnk
    calc
      _ ≤ ((k:ℝ)^2)^k*q^L := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hnk' _) (by positivity)
      _ = ((k:ℝ)*q)^(2*k)*q^(L-2*k) := by
        rw [mul_pow, mul_assoc,←pow_add,Nat.add_sub_of_le hLen,←pow_mul]
      _ ≤ b^(2*k)*(Real.exp (-D))^(L-2*k) :=
        mul_le_mul (pow_le_pow_left₀ (by positivity) hqb _) (pow_le_pow_left₀ hq.le hqV _) (by positivity) (by positivity)
      _ = Real.exp ((2*(k:ℝ))*Real.log b+((L-2*k:ℕ):ℝ)*(-D)) := by
        conv_lhs => arg 1; rw [←Real.exp_log hb0]
        rw [←Real.exp_natCast_mul,←Real.exp_natCast_mul,←Real.exp_add,Nat.cast_mul,Nat.cast_ofNat]
      _ ≤ Real.exp (-(k:ℝ)) := by
        apply Real.exp_le_exp.mpr
        have hh := mul_le_mul_of_nonneg_left hSL hD.le
        calc
          _ ≤ (2*(k:ℝ))*Real.log b-D*((l-2)*(k:ℝ)) := by nlinarith only [hh]
          _ = _ := by
            rw [←mul_assoc,hKLog]
            ring
  have hQ : (n:ℝ)^k*q^L/Real.exp (-2*((k:ℝ)*q)^3)≤Real.exp (-(k:ℝ)+2*b^3) := by
    refine (div_le_div_of_nonneg_right hPow (Real.exp_pos _).le).trans ?_
    rw [←Real.exp_sub]
    exact Real.exp_le_exp.mpr (by linarith only [hCube])
  have hD := native_finite_queried_supercritical_support_separation G univ k
    (by simpa only [card_univ,Fintype.card_fin] using hk) d q hq h1 hqHalf L t ht.le
  simp only [card_univ,Fintype.card_fin] at hD
  have hTail' := (Real.exp_le_exp.mpr hTail).trans hAs
  linarith only [hD,hTail',hQ.trans hBs]

#print axioms native_queried_supercritical_uniform_support_separation
end
end JSP960.CriticalQuery.FixedSample

