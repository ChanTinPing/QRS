module

-- Source only. Two signed interior triangle tails on the same missing mask.
public import TrueFourCycleEffectiveSignedResourceProxyPathOneClockLengthHead
public import TrueFourCycleEffectiveSignedResourceProxyPathTwoClockLengthHead
public import TrueFourCycleAdjacentOpenEndpointRestore
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset Set Matrix MeasureTheory
open scoped Classical BigOperators
noncomputable section

/-- Supplied M is an arbitrary nonnegative mask. In the open native
application it is the missing live-star pair, never the occupied
closing matrix used by the other sector. -/
theorem adjacent_open_two_signed_interior_tail {I : Type*} [Fintype I] [DecidableEq I]
    (M : Matrix I I ℝ) (hM : ∀ i j,0≤M i j)
    (F : ℝ→EffectiveEucEnd I) (Z : ℝ×ℝ→Matrix I I ℝ) (R : ℝ→Matrix I I ℝ)
    (hF : Continuous F) (hZ : Continuous Z) (hR : Continuous R)
    {U c H q : ℝ} (hU : 0≤U) (hc : 0≤c) (hH : 0≤H) (hq : 0≤q)
    (hFcap : ∀ s,‖F s‖≤c)
    (hZcap : ∀ z∈Icc 0 U ×ˢ Icc 0 U,‖effectiveMatrixCLM (I:=I) (Z z)‖≤H)
    (hRcap : ∀ s∈Icc 0 U,‖effectiveMatrixCLM (I:=I) (R s)‖≤H)
    (u : I→ℝ) (hu : ∀ i,|u i|≤q)
    (K : ℕ) (hK : 2≤K) :
    let E := fun s=>effectiveArmTotal F false s U
    let μ₀ := (volume : Measure (ℝ×ℝ)).restrict (Icc 0 U ×ˢ Icc 0 U)
    let μ₁ := (volume : Measure ℝ).restrict (Icc 0 U)
    let X₀ := effectiveEntryIntegral μ₀ (fun z=>E z.1*Z z*(E z.2)ᵀ)
    let X₁ := effectiveEntryIntegral μ₁ (fun s=>E s*R s*(E s)ᵀ)
    let P₀ (p : ℕ×ℕ) := effectiveEntryIntegral μ₀ (fun z=>
      effectiveOperatorMatrix (orderedLinkDyson false z.1 F (fun _=>1) p.1 U) *
      Z z*(effectiveOperatorMatrix (orderedLinkDyson false z.2 F (fun _=>1) p.2 U))ᵀ)
    let P₁ (p : ℕ×ℕ) := effectiveEntryIntegral μ₁ (fun z=>
      effectiveOperatorMatrix (orderedLinkDyson false z F (fun _=>1) p.1 U) *
      R z*(effectiveOperatorMatrix (orderedLinkDyson false z F (fun _=>1) p.2 U))ᵀ)
    let S (d : ℕ) := (range (K+1) ×ˢ range (K+1)).filter (fun p=>p.1+p.2+d≤K)
    let B := Real.sqrt (Fintype.card I : ℝ)*‖(1 : EffectiveEucEnd I)‖^2*H
    effectiveOccupiedAbs M (adjacentOpenEndpointWeighted u u
      ((X₀+X₁)-((∑ p∈S 2,P₀ p)+(∑ p∈S 1,P₁ p)))) ≤
      q^2*(∑ i,∑ j,M i j)*(((B*(U*U)+1)+(B*U+1))*
        (Real.exp (4*c*U)/(2:ℝ)^(K-1))) := by
  intro E μ₀ μ₁ X₀ X₁ P₀ P₁ S B
  let H₀ := X₀-(∑ p∈S 2,P₀ p)
  let H₁ := X₁-(∑ p∈S 1,P₁ p)
  have hWeigh : effectiveOccupiedAbs M (adjacentOpenEndpointWeighted u u
      ((X₀+X₁)-((∑ p∈S 2,P₀ p)+(∑ p∈S 1,P₁ p))))≤
      q^2*(effectiveOccupiedAbs M H₀+effectiveOccupiedAbs M H₁) := by
    unfold effectiveOccupiedAbs
    simp only [mul_add,mul_sum,←sum_add_distrib]
    apply sum_le_sum
    intro i _
    apply sum_le_sum
    intro j _
    have h : |(adjacentOpenEndpointWeighted u u
        ((X₀+X₁)-((∑ p∈S 2,P₀ p)+(∑ p∈S 1,P₁ p)))) i j|≤
        q^2*(|H₀ i j|+|H₁ i j|) := by
      have ha : ((X₀+X₁)-((∑ p∈S 2,P₀ p)+(∑ p∈S 1,P₁ p))) i j=H₀ i j+H₁ i j := by
        simp only [H₀,H₁,Matrix.add_apply,Matrix.sub_apply]
        ring
      unfold adjacentOpenEndpointWeighted
      rw [ha]
      simp only [abs_mul]
      have hU : |u i| * |u j|≤q^2 := by
        rw [pow_two]
        exact mul_le_mul (hu i) (hu j) (abs_nonneg _) hq
      have hX := abs_add_le (H₀ i j) (H₁ i j)
      calc
        _= (|u i| * |u j|)*|H₀ i j+H₁ i j| := by ring
        _≤q^2*(|H₀ i j|+|H₁ i j|) :=
          mul_le_mul hU hX (abs_nonneg _) (sq_nonneg _)
    exact (mul_le_mul_of_nonneg_left h (hM i j)).trans_eq (by ring)
  have h0 := effective_proxy_two_clock_length_head M hM F Z hF hZ hU hU hc hH hFcap hZcap hK
  dsimp only at h0
  have h1 := effective_proxy_one_clock_length_head M hM F R hF hR hU hU hc hH hFcap
    (by simpa only [min_self] using hRcap) (show 1≤K by omega)
  dsimp only at h1
  simp only [min_self] at h1
  have hExp : 2*c*(U+U)=4*c*U := by ring
  rw [hExp,show K-2+1=K-1 by omega] at h0
  rw [hExp,show K-1+1=K by omega] at h1
  have hDen : (2:ℝ)^(K-1)≤(2:ℝ)^K := pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
  have hRhs :
      (∑ i,∑ j,M i j)*((B*U+1)*(Real.exp (4*c*U)/(2:ℝ)^K))≤
      (∑ i,∑ j,M i j)*((B*U+1)*(Real.exp (4*c*U)/(2:ℝ)^(K-1))) := by
    apply mul_le_mul_of_nonneg_left _ (sum_nonneg fun i _=>sum_nonneg fun j _=>hM i j)
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (Real.exp_nonneg _)
      (by positivity) hDen) (by unfold B; positivity)
  refine hWeigh.trans ((mul_le_mul_of_nonneg_left (add_le_add h0 (h1.trans hRhs))
    (sq_nonneg _)).trans_eq ?_)
  ring

#print axioms adjacent_open_two_signed_interior_tail
end
end JSP960.TrueFourCycle
