module

public import TrueFourCycleEffectiveSignedResourceProxyPathShiftedPhaseTail
@[expose] public section

namespace JSP960.TrueFourCycle
open Filter Finset Set
open scoped Topology BigOperators
noncomputable section

/-- Process the actual total-length cutoff before replacing the signed
rectangle by its infinite Dyson limit. The error remains the positive
factorial tail; a fixed-length retained head is literally stable as
the surrounding rectangular truncation grows. -/
theorem effective_proxy_dyson_rectangle_total_length_cut
    (f : ℕ×ℕ→ℝ) {L U V C : ℝ} {M o : ℕ} (hM : o≤M)
    (hU : 0≤U) (hV : 0≤V) (hC : 0≤C)
    (hF : ∀ p,|f p|≤C^(p.1+p.2)*effectiveFactorialLengthWeight U V p)
    (hLimit : Tendsto (fun n : ℕ=>∑ p∈range n ×ˢ range n,f p) atTop (𝓝 L)) :
    |L-(∑ p∈(range (M+1) ×ˢ range (M+1)).filter
      (fun p=>p.1+p.2+o≤M),f p)|≤Real.exp (2*C*(U+V))/(2:ℝ)^(M-o+1) := by
  let head := (range (M+1) ×ˢ range (M+1)).filter (fun p=>p.1+p.2+o≤M)
  let b := ∑ p∈head,f p
  have hStable (n : ℕ) (hn : M+1≤n) :
      (range n ×ˢ range n).filter (fun p=>p.1+p.2+o≤M)=head := by
    ext p
    simp only [head,mem_filter,mem_product,Finset.mem_range]
    constructor
    · rintro ⟨_,h⟩
      exact ⟨⟨by omega,by omega⟩,h⟩
    · rintro ⟨⟨h₁,h₂⟩,h⟩
      exact ⟨⟨h₁.trans_le hn,h₂.trans_le hn⟩,h⟩
  have hLim :
      Tendsto (fun n : ℕ=>|(∑ p∈range n ×ˢ range n,f p)-b|) atTop (𝓝 |L-b|) :=
    (hLimit.sub_const b).abs
  refine le_of_tendsto hLim ?_
  filter_upwards [eventually_ge_atTop (M+1)] with n hn
  have H := effective_proxy_shifted_positive_phase_tail (range n) (range n)
    hM f hU hV hC (fun p _=>hF p)
  rw [hStable n hn] at H
  exact H

#print axioms effective_proxy_dyson_rectangle_total_length_cut
end
end JSP960.TrueFourCycle
