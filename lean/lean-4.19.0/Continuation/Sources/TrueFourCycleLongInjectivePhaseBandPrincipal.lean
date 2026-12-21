module

public import TrueFourCycleLongInjectivePhaseBand
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset Set MeasureTheory
open scoped Classical BigOperators
noncomputable section

/-- Lower positive trunk cutoff costs a fixed short polynomial, not
the positive exponential of the complete trunk history. -/
theorem longInjective_phase_band_principal
    (S : ℝ) (hS : 0≤S) (K J L r : ℕ) (hr : 1≤r) (hrK : r≤K+1) (hL : L≤J)
    (ε : ℝ) (hε : 0≤ε) (hε₁ : ε≤1)
    (hK : (1/2:ℝ)^(K+1)*Real.exp (4*S)≤ε)
    (hJ : (1/2:ℝ)^(J+1)*Real.exp (2*S)≤ε) :
    |longInjectiveFiniteBand K J L r S|≤
      S*(1+ε+(r:ℝ)*(1+2*S)^r)*(longInjectivePhaseBudget L S+3*ε) := by
  rw [longInjective_finite_band_exact K J L r S hr hrK hL,abs_neg]
  let f (u : ℝ) := (longInjectiveAlternatingPhase K (2*(S-u))-
          longInjectiveAlternatingPhase (r-1) (2*(S-u)))*
        (longInjectiveAlternatingPhase J u^2-longInjectiveAlternatingPhase L u^2)
  have hP (u : ℝ) (hu : u∈Icc 0 S) : |f u|≤
      (1+ε+(r:ℝ)*(1+2*S)^r)*(longInjectivePhaseBudget L S+3*ε) := by
    let x := 2*(S-u)
    have hx : 0≤x := by unfold x; linarith only [hu.2]
    have hX : x≤1+2*S := by unfold x; linarith only [hu.1]
    have hLong := longInjective_phase_taylor_tail K x hx
    have hE : |Real.exp (-x)-longInjectiveAlternatingPhase K x|≤ε :=
      hLong.trans ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
        unfold x
        linarith only [hu.1])) (by positivity)).trans hK)
    have hA : |longInjectiveAlternatingPhase K x|≤1+ε := by
      calc
        _ = |(longInjectiveAlternatingPhase K x-Real.exp (-x))+Real.exp (-x)| := by
          rw [sub_add_cancel]
        _ ≤ ε+1 := (abs_add_le _ _).trans (add_le_add
          (by rw [abs_sub_comm]; exact hE) (by
            rw [abs_of_pos (Real.exp_pos _)]
            exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)))
        _ = _ := add_comm _ _
    have hB : |longInjectiveAlternatingPhase (r-1) x|≤(r:ℝ)*(1+2*S)^r := by
      unfold longInjectiveAlternatingPhase
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hRange : r-1+1=r := by omega
      rw [hRange]
      calc
        _ ≤ ∑ _k∈range r,(1+2*S)^r := by
          refine sum_le_sum (fun k hk=>?_ )
          have hk' : k≤r := Nat.le_of_lt (mem_range.mp hk)
          unfold longInjectivePhaseTerm
          rw [abs_div,abs_pow,abs_neg,abs_of_nonneg hx,abs_of_nonneg (Nat.cast_nonneg _)]
          calc
            _ ≤ x^k := div_le_self (by positivity)
              (by exact_mod_cast Nat.factorial_pos k)
            _ ≤ (1+2*S)^k := pow_le_pow_left₀ hx hX k
            _ ≤ _ := pow_le_pow_right₀ (by linarith) hk'
        _ = _ := by simp [nsmul_eq_mul]
    have hShort := longInjective_phase_taylor_tail J u hu.1
    have hShort' : |Real.exp (-u)-longInjectiveAlternatingPhase J u|≤ε :=
      hShort.trans ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
        linarith only [hu.2])) (by positivity)).trans hJ)
    let y := longInjectiveAlternatingPhase J u
    let g := Real.exp (-u)
    have hg : 0<g := Real.exp_pos _
    have hg1 : g≤1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu.1)
    have hy : |y|≤1+ε := by
      have H := abs_add_le (y-g) g
      rw [sub_add_cancel,abs_sub_comm y g,abs_of_pos hg] at H
      linarith only [H,hShort',hg1]
    have hSq : |y^2-g^2|≤3*ε := by
      rw [show y^2-g^2=(y-g)*(y+g) by ring,abs_mul,abs_sub_comm y g]
      have H := (abs_add_le y g).trans (add_le_add hy (show |g|≤1 by rwa [abs_of_pos hg]))
      have H' : |y+g|≤3 := H.trans (by linarith)
      exact (mul_le_mul hShort' H' (abs_nonneg _) hε).trans_eq (by ring)
    have hG : |g^2-longInjectiveAlternatingPhase L u^2|≤longInjectivePhaseBudget L S := by
      have H := longInjective_phase_complement_bound L S u hu
      unfold longInjectivePhaseComplement at H
      have he : g^2=Real.exp (-2*u) := by unfold g; rw [pow_two,←Real.exp_add]; congr 1; ring
      exact he.symm ▸ H
    have hp := (abs_sub _ _).trans (add_le_add hA hB)
    have hq : |y^2-longInjectiveAlternatingPhase L u^2|≤longInjectivePhaseBudget L S+3*ε := by
      calc
        _ ≤ |y^2-g^2|+|g^2-longInjectiveAlternatingPhase L u^2| := abs_sub_le _ _ _
        _ ≤ _ := (add_le_add hSq hG).trans_eq (add_comm _ _)
    change |(longInjectiveAlternatingPhase K x-longInjectiveAlternatingPhase (r-1) x)*
      (y^2-longInjectiveAlternatingPhase L u^2)|≤_
    rw [abs_mul]
    exact mul_le_mul hp hq (abs_nonneg _) (by positivity)
  have H := intervalIntegral.norm_integral_le_of_norm_le_const (f:=f) (a:=0) (b:=S)
    (C:=(1+ε+(r:ℝ)*(1+2*S)^r)*(longInjectivePhaseBudget L S+3*ε))
    (fun u hu=>by
      rw [uIoc_of_le hS] at hu
      simpa only [Real.norm_eq_abs] using hP u ⟨hu.1.le,hu.2⟩)
  simpa [f,Real.norm_eq_abs,abs_of_nonneg hS,mul_assoc,mul_comm,mul_left_comm] using H
end
end JSP960.TrueFourCycle
