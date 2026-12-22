module

public import CriticalQuerySupercriticalFilterNumeric37
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Filter Predictable Reference
open scoped Classical Topology
noncomputable section

set_option maxHeartbeats 6300000 in
theorem native_degree_filter_37_quenched_support_separation (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ k : ℕ in atTop,∀ n : ℕ,n≤k^2 →
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (d : Fin n) (hk : k≤n)
        (q : ℝ) (hq : 0<q) (h1 : q<1),
        (3699/1000:ℝ)≤(k:ℝ)*q → (k:ℝ)*q≤3701/1000 →
        1-ε≤halfMassL1 (nativeHostHoleLabelledLaw G univ k
          (by simpa only [card_univ,Fintype.card_fin] using hk) d)
          (nativeERResidualLabelledLaw k q hq h1) := by
  let D := (500:ℝ)*(Real.log 32+1)
  have hD : 0<D := by unfold D; linarith only [Real.log_pos (by norm_num : (1:ℝ)<32)]
  have hkR : Tendsto (fun k : ℕ=>(k:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hSmall : Tendsto (fun k : ℕ=>Real.exp 128*(82000000/(k:ℝ))) atTop (𝓝 0) := by
    have h := hkR.inv_tendsto_atTop.const_mul (82000000:ℝ)
    simpa only [mul_zero,div_eq_mul_inv] using! h.const_mul (Real.exp 128)
  have hPowSmall : Tendsto (fun k : ℕ=>Real.exp (-(k:ℝ)+128)) atTop (𝓝 0) := by
    apply Real.tendsto_exp_atBot.comp
    apply tendsto_atBot_add_const_right _ _
    simpa only [neg_one_mul] using hkR.const_mul_atTop_of_neg (show (-1:ℝ)<0 by norm_num)
  filter_upwards [eventually_ge_atTop (100000:ℕ),hkR.eventually (eventually_ge_atTop (4/Real.exp (-D))),
    hSmall.eventually (eventually_le_nhds (show 0<ε/2 by positivity)),
    hPowSmall.eventually (eventually_le_nhds (show 0<ε/2 by positivity))] with k hK hKE hSmall hPowSmall
  intro n hnk G _ d hk q hq h1 hLo hHi
  have hK' : (100000:ℝ)≤k := by exact_mod_cast hK
  have hk0 : 0<(k:ℝ) := by linarith only [hK']
  have hqRange : q≤1/2 := by
    have hh := mul_le_mul_of_nonneg_right hK' hq.le
    linarith only [hh,hHi]
  let m := ⌊(718/1000:ℝ)*k⌋₊
  let L := ⌈(1438/1000:ℝ)*k⌉₊
  let A : ℝ := (k:ℝ)/2000
  let B : ℝ := (k:ℝ)/1000
  have hA : 0<A := by positivity
  have hB : 0<B := by positivity
  obtain ⟨hV,hE⟩ := native_one_round_37_mean_margins k q hK hq hLo hHi
  have hMu : nativeOneRoundVertexMean k 3 q+A≤m := by
    have hm : (718/1000:ℝ)*k<m+1 := Nat.lt_floor_add_one _
    unfold A
    linarith only [hV,hm,hK']
  have hLu : (L:ℝ)≤(1438/1000:ℝ)*k+1 := (Nat.ceil_lt_add_one (by positivity : 0≤(1438/1000:ℝ)*k)).le
  have hMu' : (L:ℝ)+B≤nativeOneRoundEdgeMean k 3 q := by
    unfold B
    linarith only [hE,hLu,hK']
  let f := nativePositionInducedReport k (nativeOneRoundCanvasSelect k 3)
  let Q := nativeERResidualOrdinalLaw k q hq h1
  let bad := fun y : Finset (Fin k)×Finset (Fin k×Fin k)=>m<y.1.card∨(nativeCanvasPositivePairs k y.2).card<L
  let ζ := Real.exp (-2*((k:ℝ)*q)^3)
  have hTF : Real.exp (-128:ℝ)≤ζ := by
    have h := pow_le_pow_left₀ (by positivity : 0≤(k:ℝ)*q) (hHi.trans (by norm_num : (3701/1000:ℝ)≤4)) 3
    apply Real.exp_le_exp.mpr
    norm_num at h
    linarith only [h]
  have hBudget := native_tf_one_round_bad_budget k 3 m L q A B hq h1 hqRange hA hB hMu hMu'
  have hRoll : (k.choose 2:ℝ)*q*(1-q)≤2*(k:ℝ) := by
    rw [Nat.cast_choose_two]
    have hH : ((k:ℝ)-1)*q≤4 := by linarith only [hq.le,hHi]
    have hK1 : 0≤(k:ℝ)-1 := by linarith only [hK']
    have hH' := mul_le_mul_of_nonneg_right hH (sub_nonneg.mpr h1.le)
    have hQ : ((k:ℝ)-1)*q*(1-q)≤4 := by linarith only [hH',hq.le]
    nlinarith only [mul_le_mul_of_nonneg_left hQ hk0.le]
  have hVar : eventProb (mapLaw Q f) bad≤Real.exp 128*(82000000/(k:ℝ)) := by
    have hBnd : (k.choose 2:ℝ)*q*(1-q)*(4/A^2+((1+2*(3-1):ℕ):ℝ)^2/B^2)≤82000000/(k:ℝ) := by
      refine (mul_le_mul_of_nonneg_right hRoll (by positivity)).trans_eq ?_
      unfold A B
      field_simp [hk0.ne']
      ring
    have hU := (div_le_div_of_nonneg_right hBnd (Real.exp_nonneg _)).trans
      (div_le_div_of_nonneg_left (by positivity : 0≤82000000/(k:ℝ)) (Real.exp_pos _) hTF)
    have he : (82000000/(k:ℝ))/Real.exp (-128)=Real.exp 128*(82000000/(k:ℝ)) := by
      rw [Real.exp_neg,div_inv_eq_mul,mul_comm]
    exact hBudget.trans (hU.trans_eq he)
  have hm : (m:ℝ)≤(718/1000:ℝ)*k := Nat.floor_le (by positivity)
  have hLen : (1438/1000:ℝ)*k≤L := Nat.le_ceil _
  have hmk : m≤k := by exact_mod_cast hm.trans (by nlinarith only [hk0.le] : (718/1000:ℝ)*k≤k)
  have hML : 2*m≤L := by
    have hh : (2:ℝ)*m≤L := by linarith only [hLen,hm,hk0.le]
    exact_mod_cast hh
  have hGap : (k:ℝ)/500≤((L-2*m:ℕ):ℝ) := by
    rw [Nat.cast_sub hML,Nat.cast_mul,Nat.cast_ofNat]
    linarith only [hLen,hm]
  have hqE : q≤Real.exp (-D) := by
    have hh := (div_le_iff₀ (Real.exp_pos (-D))).mp hKE
    apply le_of_mul_le_mul_right (a:=(k:ℝ)) _ hk0
    rw [mul_comm q,mul_comm (Real.exp (-D))]
    exact hHi.trans ((by norm_num : (3701/1000:ℝ)≤4).trans hh)
  have hSupport : (2^k*(n:ℝ)^m:ℝ)*q^L≤Real.exp (-(k:ℝ)) := by
    have hn : (n:ℝ)≤(k:ℝ)^2 := by exact_mod_cast hnk
    have h' : ((k:ℝ)*q)^(2*m)≤(16:ℝ)^k := by
      refine (pow_le_pow_left₀ (by positivity) (hHi.trans (by norm_num : (3701/1000:ℝ)≤4)) _).trans ?_
      rw [pow_mul,show (4:ℝ)^2=16 by norm_num]
      exact pow_le_pow_right₀ (by norm_num) hmk
    calc
      _ ≤ (2^k*((k:ℝ)^2)^m:ℝ)*q^L := by gcongr
      _ = 2^k*((k:ℝ)*q)^(2*m)*q^(L-2*m) := by
        rw [mul_assoc,mul_pow,mul_assoc (2^k:ℝ),mul_assoc,←pow_add,Nat.add_sub_of_le hML,←pow_mul]
      _ ≤ (2^k*(16:ℝ)^k)*(Real.exp (-D))^(L-2*m) := by
        gcongr
      _ = (32:ℝ)^k*(Real.exp (-D))^(L-2*m) := by
        rw [←mul_pow,show (2:ℝ)*16=32 by norm_num]
      _ = Real.exp ((k:ℝ)*Real.log 32+((L-2*m:ℕ):ℝ)*(-D)) := by
        conv_lhs => arg 1; rw [←Real.exp_log (show (0:ℝ)<32 by norm_num)]
        rw [←Real.exp_natCast_mul,←Real.exp_natCast_mul,←Real.exp_add]
      _ ≤ Real.exp (-(k:ℝ)) := by
        apply Real.exp_le_exp.mpr
        have hh := mul_le_mul_of_nonneg_left hGap hD.le
        have hEq : D*((k:ℝ)/500)=(k:ℝ)*(Real.log 32+1) := by unfold D; ring
        rw [hEq] at hh
        nlinarith only [hh]
  have hSupport' : (2^k*(n:ℝ)^m:ℝ)*q^L/ζ≤Real.exp (-(k:ℝ)+128) := by
    refine ((div_le_div_of_nonneg_right hSupport (Real.exp_nonneg _)).trans
      (div_le_div_of_nonneg_left (Real.exp_nonneg _) (Real.exp_pos _) hTF)).trans_eq ?_
    rw [←Real.exp_sub]
    ring_nf
  have hSep := native_projected_degree_support_separation G univ k
    (by simpa only [card_univ,Fintype.card_fin] using hk) d q hq h1 hqRange L m
    (nativeOneRoundCanvasSelect k 3)
  simp only [Fintype.card_fin] at hSep
  change 1-eventProb (mapLaw Q f) bad-(2^k*(n:ℝ)^m:ℝ)*q^L/ζ≤_ at hSep
  rw [native_er_uniform_relabel_is_same_TF_law]
  linarith only [hSep,hVar.trans hSmall,hSupport'.trans hPowSmall]

#print axioms native_degree_filter_37_quenched_support_separation
end
end JSP960.CriticalQuery.FixedSample

