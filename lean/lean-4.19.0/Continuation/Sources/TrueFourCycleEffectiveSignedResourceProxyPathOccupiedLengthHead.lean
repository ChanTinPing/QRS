module

public import TrueFourCycleEffectiveSignedResourceProxyPathRectangularLimitCut
public import TrueFourCycleEffectiveSignedPrefixTwoArm
@[expose] public section

namespace JSP960.TrueFourCycle
open Filter Set Finset Matrix
open scoped BigOperators Topology
noncomputable section
variable {I : Type*} [Fintype I]

/-- A length head is removed after sign-preserving grouping.  The
error is a positive per-entry factorial tail, multiplied only by
the occupied mask mass, with a common central-amplitude budget B. -/
theorem effective_proxy_occupied_total_length_head
    (M L : Matrix I I ℝ) (hM : ∀ i j,0≤M i j)
    (f : ℕ×ℕ→Matrix I I ℝ) {K o : ℕ} (hK : o≤K)
    {U V C B : ℝ} (hU : 0≤U) (hV : 0≤V) (hC : 0≤C) (hB : 0≤B)
    (hF : ∀ i j p,|f p i j|≤B*(C^(p.1+p.2)*effectiveFactorialLengthWeight U V p))
    (hLimit : ∀ i j,Tendsto (fun n : ℕ=>∑ p∈range n ×ˢ range n,f p i j) atTop (𝓝 (L i j))) :
    let S := ((range (K+1) ×ˢ range (K+1)).filter (fun p=>p.1+p.2+o≤K))
    effectiveOccupiedAbs M (L - (∑ p∈S,f p)) ≤
      (∑ i,∑ j,M i j) * ((B+1)*(Real.exp (2*C*(U+V))/(2:ℝ)^(K-o+1))) := by
  intro S
  let b := B+1
  have hb : 0<b := by dsimp [b]; linarith
  have hOne (i j : I) :
      |L i j-(∑ p∈S,f p i j)|≤ b*(Real.exp (2*C*(U+V))/(2:ℝ)^(K-o+1)) := by
    let g := fun p : ℕ×ℕ=>f p i j/b
    have hg (p : ℕ×ℕ) : |g p|≤C^(p.1+p.2)*effectiveFactorialLengthWeight U V p := by
      rw [show g p=f p i j/b from rfl,abs_div,abs_of_pos hb,div_le_iff₀ hb]
      refine (hF i j p).trans ?_
      have hW : 0≤C^(p.1+p.2)*effectiveFactorialLengthWeight U V p := by
        unfold effectiveFactorialLengthWeight
        positivity
      dsimp [b]
      nlinarith
    have hL : Tendsto (fun n : ℕ=>∑ p∈range n ×ˢ range n,g p) atTop (𝓝 (L i j/b)) := by
      simpa only [g,div_eq_mul_inv,Finset.sum_mul] using
        (hLimit i j).mul_const b⁻¹
    have hTail := effective_proxy_dyson_rectangle_total_length_cut g hK hU hV hC hg hL
    change |L i j/b-(∑ p∈S,g p)|≤_ at hTail
    simp only [g,←Finset.sum_div,←sub_div,abs_div,abs_of_pos hb] at hTail
    exact ((div_le_iff₀ hb).mp hTail).trans_eq (mul_comm _ _)
  unfold effectiveOccupiedAbs
  simp only [Matrix.sub_apply,Matrix.sum_apply]
  calc
    _ ≤ ∑ i,∑ j,M i j*(b*(Real.exp (2*C*(U+V))/(2:ℝ)^(K-o+1))) :=
      sum_le_sum fun i _=>sum_le_sum fun j _=>mul_le_mul_of_nonneg_left (hOne i j) (hM i j)
    _ = _ := by simp only [Finset.sum_mul,b]

#print axioms effective_proxy_occupied_total_length_head
end
end JSP960.TrueFourCycle
