module

public import TrueFourCycleSameMOrdinaryThickPrivateLower
public import TrueFourCycleSameMOrdinaryThickGrid
@[expose] public section

/-! Source-only quarter-cut deterministic arithmetic. The loss P is
explicit, so this notates fractional powers of n exactly rather than
silently assuming a polynomial slack is a logarithm. -/
namespace JSP960.TrueFourCycle
open Real
noncomputable section

theorem ordinary_thick_private_rates (N d k P r : ℝ)
    (hN : 1≤N) (hd : 1≤d) (hk : 1≤k) (hP : 1≤P)
    (hd2 : d^2=N*k^2) (hr' : r^4≤(k^4)⁻¹)
    (hCut : N^(1/4:ℝ)≤k) :
    let D := 4*d
    let R := 8*P*d*k
    let F := 32*P^2*N*d^2
    let M := 3*P^2*N*d/k^2
    let L := 3*P*N*d/k
    let Q := (1/2:ℝ)*(√M*√(R*F)+2*(2*D+4)*L)+(3/2:ℝ)*(16*d)*M
    r^4*Q≤512*P^3*N^(11/8:ℝ) := by
  intro D R F M L Q
  have hN' : 0<N := zero_lt_one.trans_le hN
  have hd' : 0<d := zero_lt_one.trans_le hd
  have hk' : 0<k := zero_lt_one.trans_le hk
  have hP' : 0<P := zero_lt_one.trans_le hP
  have hR : 0≤R := by unfold R; positivity
  have hF : 0≤F := by unfold F; positivity
  have hM : 0≤M := by unfold M; positivity
  have hs : 0<√k := Real.sqrt_pos.mpr hk'
  have hS2 : (√k)^2=k := Real.sq_sqrt hk'.le
  have hPow : P^5≤P^6 := pow_le_pow_right₀ hP (by norm_num)
  have hGram : √M*√(R*F)≤32*P^3*N*d^2/√k := by
    apply le_of_pow_le_pow_left₀ (n:=2) (by norm_num) (by positivity)
    rw [mul_pow,Real.sq_sqrt hM,Real.sq_sqrt (mul_nonneg hR hF),div_pow,hS2]
    have H : M*(R*F)=768*P^5*(N^2*d^4)/k := by unfold M R F; field_simp [hk'.ne']; ring
    rw [H]
    apply div_le_div_of_nonneg_right _ hk'.le
    have H' := mul_le_mul_of_nonneg_right hPow (show 0≤768*(N^2*d^4) by positivity)
    have H'' : 0≤(1024-768)*P^6*(N^2*d^4) := by positivity
    nlinarith only [H',H'']
  have hOne : 1≤√k := (Real.le_sqrt (by norm_num) hk'.le).mpr (by simpa using hk)
  have hLin : 2*(2*D+4)*L≤ 48*P*N*d*(d+1)/k := by
    unfold D L
    have H : 0≤24*P*N*d/k := by positivity
    calc
      _ = 48*P*N*d*(d+1)/k - 24*P*N*d/k := by ring
      _ ≤ _ := sub_le_self _ H
  have hRe : r^4*(2*(2*D+4)*L)≤48*P*N^(11/8:ℝ)*(1+1/d) := by
    have H : (k^4)⁻¹*(48*P*N*d*(d+1)/k)=48*P*(N^2/k^3)*(1+1/d) := by
      calc
        _ = 48*P*(N*d^2/k^5)*(1+1/d) := by field_simp [hk'.ne',hd'.ne']; ring
        _ = _ := by rw [hd2]; field_simp [hk'.ne',hd'.ne']; ring
    have hh : N^2/k^3≤N^(11/8:ℝ) := by
      have hp : N^(3/4:ℝ)≤k^3 := by
        have hh := pow_le_pow_left₀ (Real.rpow_nonneg hN'.le _) hCut 3
        rw [←Real.rpow_mul_natCast hN'.le] at hh
        convert hh using 2; norm_num
      calc
        _ ≤ N^2/(N^(3/4:ℝ)) := div_le_div_of_nonneg_left (sq_nonneg _)
          (Real.rpow_pos_of_pos hN' _) hp
        _ = N^(5/4:ℝ) := by rw [←Real.rpow_two N,←Real.rpow_sub hN']; congr 1; norm_num
        _ ≤ N^(11/8:ℝ) := Real.rpow_le_rpow_of_exponent_le hN (by norm_num)
    refine ((mul_le_mul hr' hLin (by unfold D; positivity) (by positivity)).trans_eq H).trans ?_
    gcongr
  have hScaled : N*d^2/(k^4*√k)≤N^(11/8:ℝ) := by
    rw [hd2]
    have hId : N*(N*k^2)/(k^4*√k)=N^2/(k^(5/2:ℝ)) := by
      have H : k^2*√k=k^(5/2:ℝ) := by rw [Real.sqrt_eq_rpow,←Real.rpow_two k,←Real.rpow_add hk']; congr 1; norm_num
      rw [←H]
      field_simp [hk'.ne',hs.ne']
      ring
    rw [hId]
    have hK : N^(5/8:ℝ)≤k^(5/2:ℝ) := by
      have H := Real.rpow_le_rpow (Real.rpow_nonneg hN'.le _) hCut (by norm_num : (0:ℝ)≤5/2)
      rw [←Real.rpow_mul hN'.le] at H
      convert H using 2; norm_num
    refine (div_le_div_of_nonneg_left (sq_nonneg _) (Real.rpow_pos_of_pos hN' _) hK).trans_eq ?_
    rw [←Real.rpow_two N,←Real.rpow_sub hN']
    congr 1
    norm_num
  have hG' : r^4*(√M*√(R*F))≤32*P^3*N^(11/8:ℝ) := by
    refine (mul_le_mul hr' hGram (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (by positivity)).trans ?_
    calc
      _ = 32*P^3*(N*d^2/(k^4*√k)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hScaled (by positivity)
  have hQ' : r^4*((3/2:ℝ)*(16*d)*M)≤72*P^2*N^(11/8:ℝ) := by
    have H : (3/2:ℝ)*(16*d)*M=72*P^2*(N*d^2/k^2) := by unfold M; ring
    rw [H]
    calc
      _ ≤ (k^4)⁻¹*(72*P^2*(N*d^2/k^2)) := mul_le_mul_of_nonneg_right hr' (by positivity)
      _ = 72*P^2*(N*d^2/(k^4*k^2)) := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        refine (div_le_div_of_nonneg_left (by positivity) (by positivity) ?_).trans hScaled
        have hsle : √k ≤ k := (le_mul_of_one_le_right hs.le hOne).trans_eq
          ((sq (√k)).symm.trans hS2)
        exact mul_le_mul_of_nonneg_left (hsle.trans (by simpa only [sq] using
          (le_mul_of_one_le_right hk'.le hk))) (by positivity)
  have hNpow : 0≤N^(11/8:ℝ) := Real.rpow_nonneg hN'.le _
  have hSmall : 1+1/d≤2 := by
    rw [one_div]
    linarith only [inv_le_one_of_one_le₀ hd]
  have hP2 : P^2≤P^3 := pow_le_pow_right₀ hP (by norm_num)
  have hP1 : P≤P^3 := by simpa only [pow_one] using pow_le_pow_right₀ hP (show 1≤3 by norm_num)
  have hRe' : r^4*(2*(2*D+4)*L)≤96*P^3*N^(11/8:ℝ) :=
    hRe.trans ((mul_le_mul_of_nonneg_left hSmall (by positivity)).trans
      (by nlinarith only [mul_le_mul_of_nonneg_right hP1 hNpow]))
  unfold Q
  nlinarith only [hG',hRe',hQ',mul_le_mul_of_nonneg_right hP2 hNpow,
    mul_nonneg (pow_nonneg hP'.le 3) hNpow]

#print axioms ordinary_thick_private_rates
end
end JSP960.TrueFourCycle
