module

public import TrueFourCycleEffectiveSignedResourceProxyPathActualMarginalMatrixDelta
public import TrueFourCycleEffectiveProxySignedCycleOneSided
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset Filter Matrix MeasureTheory Real
open JSP960.CodegreeMomentAssembly JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookPrivateCavity.SameM JSP960.BookPrivateCavity.SameM.DegreeEnergy
open scoped Classical BigOperators Topology Matrix
noncomputable section

set_option maxHeartbeats 7000000 in
/-- One-sided finite comparison of the two actual conditional fields.
The signed C4 normalization is unoriented (/8), so no hidden factor
of eight remains after returning to the canonical live-edge sums. -/
theorem effective_proxy_actual_conditional_cycle_lower
    {n : ℕ} (hn : 1≤n) (h : PrefixTrace (lowerCommonSteps n)) (base : Offer)
    (τ : RawProxyFace n h)
    (K : C(ClockWindow,(RawProxyEdge n h×RawProxyFace n h)→ℝ))
    (hK : Tendsto (rawProxyRefCatalog n h).depthMap atTop (𝓝 K))
    (hSort : ∀ e∈(rawProxyHost n h).toFinset,e.1<e.2)
    (hBound : ∀ e∈(rawProxyHost n h).toFinset,e.2<n)
    (q G : ℝ) (_hG : 0≤G) (hq : |q|≤(n:ℝ)^(-99/200:ℝ)) :
    let A : Matrix (Fin n) (Fin n) ℝ := nativePrefixGradientField n (rawProxyHost n h) base
    let B : Matrix (Fin n) (Fin n) ℝ := effectiveProxyActualConditionalMatrix n h
    let δ := nativeProxyConditionalDelta n h K
    (∀ u v,A u v∈Set.Icc (0:ℝ) 2) → (∀ u v,B u v∈Set.Icc (0:ℝ) 2) →
    (∀ u,(∑ v,A u v)≤6*Real.sqrt (n:ℝ)) →
    (∀ u,(∑ v,B u v)≤6*Real.sqrt (n:ℝ)) →
    (∀ u v,|signedGradient (signedCenter A q) u v|≤G) →
    signedC4 (signedCenter A q) - G*(∑ e,|δ e|) -
      78*Real.sqrt (n:ℝ)*(∑ e,(δ e)^2) ≤ signedC4 (signedCenter B q) := by
  classical
  intro A B δ ha hb hAr hBr hDv
  let N := (n:ℝ)
  let R := 26*Real.sqrt N
  let W : Matrix (Fin n) (Fin n) ℝ := signedCenter A q
  let E : Matrix (Fin n) (Fin n) ℝ := B-A
  have hN : (1:ℝ)≤N := by unfold N; exact_mod_cast hn
  have hN₀ : 0<N := zero_lt_one.trans_le hN
  have hR : 0≤R := by unfold R; positivity
  have hPow : N*q^2≤Real.sqrt N := by
    rw [Real.sqrt_eq_rpow]
    have H := pow_le_pow_left₀ (abs_nonneg q) hq 2
    rw [sq_abs] at H
    calc
      _ ≤ N*(N^(-99/200:ℝ))^2 := mul_le_mul_of_nonneg_left H hN₀.le
      _ = N^(1/100:ℝ) := by
        have hZ : (N^(-99/200:ℝ))^2=N^(-99/100:ℝ) := by
          rw [pow_two,←Real.rpow_add hN₀]
          norm_num
        rw [hZ]
        calc
          _ = N^(1:ℝ)*N^(-99/100:ℝ) := by rw [Real.rpow_one]
          _ = _ := by rw [←Real.rpow_add hN₀]; norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hN (by norm_num)
  have hCentered (M : Matrix (Fin n) (Fin n) ℝ)
      (hM : ∀ a b,M a b∈Set.Icc (0:ℝ) 2) (hMr : ∀ a,∑ b,M a b≤6*Real.sqrt N)
      (u : Fin n) : effectiveProxyRowSquare (signedCenter M q u)≤R := by
    have H := effective_proxy_centered_square_row M q hM (by norm_num) hMr u
    simp only [Fintype.card_fin] at H
    have hdec : (fun a b : Fin n=>Classical.propDecidable (a=b)) = (inferInstance : DecidableEq (Fin n)) :=
      Subsingleton.elim _ _
    rw [hdec] at H
    refine le_trans H ?_
    change 2*2*(6*Real.sqrt N)+2*N*q^2≤26*Real.sqrt N
    nlinarith only [hPow]
  have hEq : W+E=Matrix.of (signedCenter B q) :=
    by
      ext i j
      change signedCenter A q i j + (B i j - A i j) = signedCenter B q i j
      simp only [signedCenter]
      ring
  have hAS (u v : Fin n) : A u v=A v u := by
    have hEdge : canonicalEdge u.val v.val=canonicalEdge v.val u.val := by
      simp [canonicalEdge,min_comm,max_comm]
    unfold A nativePrefixGradientField
    by_cases huv : u=v
    · simp [huv]
    · rw [ite_eq_right huv,ite_eq_right (Ne.symm huv),hEdge]
  have hBS (u v : Fin n) : B u v=B v u := by
    unfold B effectiveProxyActualConditionalMatrix
    have hEdge : canonicalEdge u.val v.val=canonicalEdge v.val u.val := by
      simp [canonicalEdge,min_comm,max_comm]
    simp only [hEdge,ne_comm]
  have hAz (u : Fin n) : A u u=0 := by simp [A,nativePrefixGradientField]
  have hBz (u : Fin n) : B u u=0 := by
    unfold B effectiveProxyActualConditionalMatrix mean
    simp [pind]
  have hS (u v : Fin n) : W u v=W v u := by unfold W; simp only [signedCenter,hAS u v,eq_comm]
  have hES (u v : Fin n) : E u v=E v u := by unfold E; simp only [Matrix.sub_apply,hAS u v,hBS u v]
  have hWz (u : Fin n) : W u u=0 := by unfold W; simp [signedCenter,hAz]
  have hEz (u : Fin n) : E u u=0 := by unfold E; simp only [Matrix.sub_apply,hAz,hBz,sub_zero]
  have hDelta : E = effectiveProxyLiveScalarMatrix (rawProxyHost n h) δ :=
    effective_proxy_actual_marginal_matrix_delta n h base τ K hK
  have hEL : (∑ i,∑ j,|E i j|)=2*(∑ e,|δ e|) := by
    rw [hDelta]
    exact effective_proxy_live_scalar_matrix_sum _ δ abs abs_zero hSort hBound
  have hE₂ : (∑ i,effectiveProxyRowSquare (E i))=2*(∑ e,(δ e)^2) := by
    unfold effectiveProxyRowSquare
    rw [hDelta]
    exact effective_proxy_live_scalar_matrix_sum _ δ (fun x=>x^2) (by norm_num) hSort hBound
  have hGrad :
      |∑ i,∑ j,signedGradient W i j*E i j|≤2*G*(∑ e,|δ e|) := by
    have HH : |∑ i,∑ j,signedGradient W i j*E i j|≤G*(∑ i,∑ j,|E i j|) := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      rw [mul_sum]
      refine sum_le_sum fun i _=> (abs_sum_le_sum_abs _ _).trans ?_
      rw [mul_sum]
      exact sum_le_sum fun j _=>by rw [abs_mul];exact mul_le_mul_of_nonneg_right (hDv i j) (abs_nonneg _)
    exact HH.trans_eq (by rw [hEL];ring)
  have H := effective_proxy_signed_cycle_one_sided W E hS hES hWz hEz
    (hCentered A ha hAr) (fun i=>by rw [hEq];exact hCentered B hb hBr i)
  rw [hEq,hE₂] at H
  unfold W R at H
  unfold W at hGrad
  change 8*signedC4 (signedCenter A q)+4*(∑ i,∑ j,signedGradient (signedCenter A q) i j*E i j)-
      12*(26*Real.sqrt (n:ℝ))*(2*∑ e,(δ e)^2) ≤ 8*signedC4 (signedCenter B q) at H
  linarith only [H,(abs_le.mp hGrad).1]

#print axioms effective_proxy_actual_conditional_cycle_lower
end
end JSP960.TrueFourCycle
