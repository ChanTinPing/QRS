module

public import TrueFourCyclePrefixCenterTail
@[expose] public section

namespace JSP960.TrueFourCycle
open Real Finset Filter JSP960.CriticalQuery.FixedSample JSP960.TerminalDegreeAdaptive
open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.RemovalTerminalLaw
open JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.CodegreeMomentAssembly
open scoped Classical BigOperators Topology
noncomputable section

def nativePrefixCenterRadius (n : ℕ) : ℝ :=
  (n:ℝ)^(-(terminalUniformDegreeExponent/2))

theorem native_prefix_center_polynomial_any_cut :
    ∀ᶠ n : ℕ in atTop, ∀ s : ℕ,
      prob (actualRankLaw (physicalCompleteOffers n)) (fun r=>decide
        (4*nativePrefixCenterRadius n*(nativeDegreeScale n/(n:ℝ))≤
          |nativePrefixCenterAt n s r-nativeDegreeScale n/(n:ℝ)|)) ≤
        8*nativePrefixCenterRadius n+4*(n:ℝ)^(-2:ℝ) := by
  filter_upwards [native_prefix_center_tail_from_degree 4 (by norm_num),eventually_ge_atTop (2:ℕ)]
    with n hTail hn
  intro s
  let N := (n:ℝ)
  let d := nativeDegreeScale n
  let ρ := nativePrefixCenterRadius n
  let b := terminalUniformDegreeExponent
  let c := N*d/2
  have hn2 : (2:ℝ)≤N := by dsimp [N]; exact_mod_cast hn
  have hn1 : 1≤N := by linarith
  have hn0 : 0<N := by linarith
  have hn' : 0<N-1 := by linarith
  have hd1 : 1≤d := by
    unfold d nativeDegreeScale
    exact Real.one_le_sqrt.mpr (by linarith)
  have hd : 0<d := by linarith
  have hρ : 0<ρ := Real.rpow_pos_of_pos hn0 _
  have hb : 0<b := terminalUniformDegreeExponent_pos
  have hb2 : b/2≤1 := by
    norm_num [b,terminalUniformDegreeExponent,terminalUniformDegreeA,canonicalBFLGamma,canonicalBFLM]
  have hρL : N⁻¹≤ρ := by
    rw [←Real.rpow_neg_one N]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  have hη : 0<ρ*(d/(N-1)) := by positivity
  have hOld := hTail s (ρ*(d/(N-1))) hη
  have hEvent (r : OriginalRank n) :
      4*ρ*(d/N)≤|nativePrefixCenterAt n s r-d/N| →
        ρ*(d/(N-1))≤|nativePrefixCenterAt n s r-d/(N-1)| := by
    intro H
    have hInv : 1/(N-1)≤2*ρ := by
      rw [one_div]
      refine (show (N-1)⁻¹≤2*N⁻¹ by
        rw [←one_div,←one_div,←mul_div_assoc]
        apply (div_le_div_iff₀ hn' hn0).2
        linarith).trans (mul_le_mul_of_nonneg_left hρL (by norm_num))
    have hS : d/(N-1)-d/N≤2*ρ*(d/N) := by
      rw [show d/(N-1)-d/N=(1/(N-1))*(d/N) by field_simp [hn0.ne',hn'.ne']; ring]
      exact mul_le_mul_of_nonneg_right hInv (by positivity)
    have hU : d/(N-1)≤2*(d/N) := by
      rw [←mul_div_assoc]
      apply (div_le_div_iff₀ hn' hn0).2
      nlinarith only [mul_nonneg hd.le (show 0≤N-2 by linarith)]
    have hNon : 0≤d/(N-1)-d/N := by
      exact sub_nonneg.mpr (div_le_div_of_nonneg_left hd.le hn' (by linarith))
    let q := nativePrefixCenterAt n s r
    have hTri := abs_add_le (q-d/(N-1)) (d/(N-1)-d/N)
    rw [show q-d/(N-1)+(d/(N-1)-d/N)=q-d/N by ring,abs_of_nonneg hNon] at hTri
    have hPay := mul_le_mul_of_nonneg_left hU hρ.le
    change 4*ρ*(d/N)≤|q-d/N| at H
    nlinarith only [H,hTri,hS,hPay]
  have hScale : ρ*(d/(N-1))*(N*(N-1))/2=ρ*c := by
    unfold c
    field_simp [hn'.ne']
    ring
  have hρc : 0<ρ*c := by unfold c; positivity
  have hρcL : (1:ℝ)/2≤ρ*c := by
    have H : 1≤ρ*N := by
      unfold N at hn0 ⊢
      exact (inv_le_iff_one_le_mul₀ hn0).mp hρL
    unfold c
    nlinarith only [H,mul_le_mul_of_nonneg_left hd1 (show 0≤ρ*N by positivity)]
  have hRad : terminalHostDegreeRadius n=8*ρ^2 := by
    unfold ρ nativePrefixCenterRadius terminalHostDegreeRadius
    rw [←Real.rpow_natCast,←Real.rpow_mul hn0.le]
    congr 2
    change -b=-(b/2)*(2:ℝ)
    ring
  have hDecay : N^2*(N^(-4:ℝ)) = N^(-2:ℝ) := by
    rw [←Real.rpow_natCast,←Real.rpow_add hn0]
    norm_num
  apply (prob_mono_on _ _ _ (fun r _ hr=>decide_eq_true (hEvent r (of_decide_eq_true hr)))).trans
  refine hOld.trans ?_
  rw [hScale,hRad]
  change (8*ρ^2*c+2*N^2*N^(-4:ℝ))/(ρ*c)≤8*ρ+4*N^(-2:ℝ)
  have hD : 2*N^2*N^(-4:ℝ)=2*N^(-2:ℝ) := by rw [mul_assoc,hDecay]
  rw [hD,add_div]
  have hFirst : 8*ρ^2*c/(ρ*c)=8*ρ := by
    have hc0 : 0<c := by unfold c; positivity
    field_simp [hρ.ne',hc0.ne']
    ring
  rw [hFirst]
  apply add_le_add_left
  apply (div_le_iff₀ hρc).2
  nlinarith only [mul_le_mul_of_nonneg_left hρcL (show 0≤4*N^(-2:ℝ) by positivity)]

#print axioms native_prefix_center_polynomial_any_cut
end
end JSP960.TrueFourCycle
