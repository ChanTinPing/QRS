module

public import TrueFourCycleLongInjectivePhaseTruncation
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Set Finset
open scoped BigOperators
noncomputable section

theorem longInjective_phase_cube_principal
    (S : ℝ) (hS : 0≤S) (K J L : ℕ) (hL : L≤J)
    (ε : ℝ) (hε : 0≤ε) (hε₁ : ε≤1)
    (hK : (1/2:ℝ)^(K+1)*Real.exp (4*S)≤ε)
    (hJ : (1/2:ℝ)^(J+1)*Real.exp (2*S)≤ε) :
    |∑ k∈range (K+1),∑ a∈range (J+1),∑ b∈range (J+1),
      (if L<a ∨ L<b then longInjectiveSignedPhaseAtom S k a b else 0)|≤
      S*((1+ε)*longInjectivePhaseBudget L S+6*ε) := by
  rw [longInjective_phase_signed_cube S K J L hL,abs_neg]
  let f (u : ℝ) := longInjectiveAlternatingPhase K (2*(S-u))*
    (longInjectiveAlternatingPhase J u^2-longInjectiveAlternatingPhase L u^2)
  have hP (u : ℝ) (hu : u∈Icc 0 S) : |f u|≤(1+ε)*longInjectivePhaseBudget L S+6*ε := by
    let p := longInjectiveAlternatingPhase K (2*(S-u))
    let r := longInjectiveAlternatingPhase J u
    let l := longInjectiveAlternatingPhase L u
    let e := Real.exp (-2*(S-u))
    let g := Real.exp (-u)
    have hPos : 0≤(2*(S-u)) := by linarith only [hu.2]
    have hA : |e-p|≤ε := by
      unfold e
      rw [neg_mul]
      refine (longInjective_phase_taylor_tail K _ hPos).trans ?_
      refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)) hK
      linarith only [hu.1]
    have hB : |g-r|≤ε := (longInjective_phase_taylor_tail J u hu.1).trans
      ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hu.2])) (by positivity)).trans hJ)
    have he₁ : e≤1 := Real.exp_le_one_iff.mpr (by linarith only [hu.2])
    have hg₁ : g≤1 := Real.exp_le_one_iff.mpr (by linarith only [hu.1])
    have he₀ : 0<e := Real.exp_pos _
    have hg₀ : 0<g := Real.exp_pos _
    have hp : |p|≤1+ε := by
      have H := abs_add_le (p-e) e
      rw [sub_add_cancel,abs_sub_comm p e,abs_of_pos he₀] at H
      linarith
    have hr : |r|≤1+ε := by
      have H := abs_add_le (r-g) g
      rw [sub_add_cancel,abs_sub_comm r g,abs_of_pos hg₀] at H
      linarith
    have hSq : |r^2-g^2|≤3*ε := by
      rw [show r^2-g^2=(r-g)*(r+g) by ring,abs_mul,abs_sub_comm r g,mul_comm (3:ℝ) ε]
      refine mul_le_mul hB ?_ (abs_nonneg _) hε
      exact (abs_add_le _ _).trans (by rw [abs_of_pos hg₀]; linarith)
    have hGlob : |g^2-l^2|≤longInjectivePhaseBudget L S := by
      have h := longInjective_phase_complement_bound L S u hu
      unfold longInjectivePhaseComplement at h
      have he : g^2=Real.exp (-2*u) := by
        unfold g
        rw [pow_two,←Real.exp_add]
        congr 1
        ring
      simpa only [he] using h
    change |p*(r^2-l^2)|≤_
    rw [show p*(r^2-l^2)=p*(g^2-l^2)+p*(r^2-g^2) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    have h0 : 0≤longInjectivePhaseBudget L S := by unfold longInjectivePhaseBudget; positivity
    have H := add_le_add (mul_le_mul hp hGlob (abs_nonneg _) (by linarith))
      (mul_le_mul hp hSq (abs_nonneg _) (by linarith))
    refine H.trans ?_
    nlinarith only [mul_le_mul_of_nonneg_right hε₁ (show 0≤3*ε by positivity)]
  have H := intervalIntegral.norm_integral_le_of_norm_le_const (f:=f)
    (fun u hu=>by rw [uIoc_of_le hS] at hu; simpa only [Real.norm_eq_abs] using hP u ⟨hu.1.le,hu.2⟩)
  simpa [f,Real.norm_eq_abs,abs_of_nonneg hS,mul_comm] using H

end
end JSP960.TrueFourCycle
