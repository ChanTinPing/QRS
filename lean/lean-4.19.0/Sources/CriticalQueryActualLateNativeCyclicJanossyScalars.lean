module

public import CriticalQueryActualLateNativeCyclicIntensityWindow
public import CriticalQueryTrueResidualForestNativeCoreJanossyVeto
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section

theorem native_short_core_bernoulli_inflation (M : ℕ) (b : ℝ) (hb : 0≤b)
    (hSmall : (M:ℝ)*b≤1/2) :
    (1+b)^M-1≤2*(M:ℝ)*b ∧ (1+b)^M≤2 := by
  have h : (1+b)^M*(1-(M:ℝ)*b)≤1 := by
    clear hSmall
    induction M with
    | zero => simp
    | succ M ih =>
      rw [pow_succ,Nat.cast_succ,mul_assoc]
      have hh : (1+b)*(1-((M:ℝ)+1)*b)≤1-(M:ℝ)*b := by
        nlinarith only [mul_nonneg (show 0≤(M:ℝ)+1 by positivity) (sq_nonneg b)]
      exact (mul_le_mul_of_nonneg_left hh (by positivity)).trans ih
  have hNon := pow_nonneg (show 0≤1+b by positivity) M
  have hPos : 0<1-(M:ℝ)*b := by linarith
  have h2 : (1+b)^M≤2 := by
    nlinarith only [h,mul_le_mul_of_nonneg_left
      (show (1/2:ℝ)≤1-(M:ℝ)*b by linarith) hNon]
  have hB := mul_le_mul_of_nonneg_right h2 (show 0≤(M:ℝ)*b by positivity)
  exact ⟨by nlinarith only [h,hB],h2⟩

theorem native_short_core_veto_scale
    (M : ℕ) (Λ b s x hi η : ℝ)
    (hΛ : 0≤Λ) (hb : 0≤b) (hSmall : (M:ℝ)*b≤1/2) (hHi : 0≤hi)
    (hGap : Λ+η≤s*x^2/8) :
    (((1+b)^M-1)+2*hi^3*(1+b)^M)*Λ+Real.exp (Λ-s*x^2/8)≤
      (2*(M:ℝ)*b+4*hi^3)*Λ+Real.exp (-η) := by
  obtain ⟨h1,h2⟩ := native_short_core_bernoulli_inflation M b hb hSmall
  have hB := mul_le_mul_of_nonneg_left h2 (show 0≤2*hi^3 by positivity)
  have hC := mul_le_mul_of_nonneg_right (add_le_add h1 hB) hΛ
  have hD : Real.exp (Λ-s*x^2/8)≤Real.exp (-η) := Real.exp_le_exp.mpr (by linarith)
  convert add_le_add hC hD using 1
  ring

theorem native_short_core_frontier_inflation (V U r s x : ℝ)
    (hV : 0<V) (hr : 0≤r) (hrs : s≤r)
    (hx : 0≤x) (hx1 : x≤1/3) (hU : (1-x)*V≤U) :
    (s/U)*(1+x)≤(r/V)*(1+3*x) := by
  have hN : 0<(1-x)*V := mul_pos (by linarith) hV
  have hU' : 0<U := hN.trans_le hU
  have hI : s/U≤r/((1-x)*V) :=
    (div_le_div_of_nonneg_right hrs hU'.le).trans (div_le_div_of_nonneg_left hr hN hU)
  refine (mul_le_mul_of_nonneg_right hI (by positivity)).trans ?_
  have hScale : (1+x)/(1-x)≤1+3*x := by
    apply (div_le_iff₀ (show 0<1-x by linarith)).mpr
    nlinarith only [mul_nonneg hx (show 0≤1-3*x by linarith)]
  have hE : r/((1-x)*V)*(1+x)=r/V*((1+x)/(1-x)) := by
    field_simp [hV.ne',show 1-x≠0 by linarith,hN.ne']
    simp [mul_comm V (1-x)]
  rw [hE]
  exact mul_le_mul_of_nonneg_left hScale (by positivity)

#print axioms native_short_core_veto_scale
end
end JSP960.CriticalQuery.FixedSample

