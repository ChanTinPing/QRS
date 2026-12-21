module

public import TrueFourCycleEffectiveSignedResourceProxyLocalAux
@[expose] public section

namespace JSP960.TrueFourCycle
noncomputable section

/-- During the bootstrap, the ordinary—not clipped—omitted readout is
nonnegative and at most twice Q; it can legitimately be used for the
passive multiplier in the source envelope. -/
theorem effective_proxy_local_box_readout {r m I J P K Q ρ : ℝ}
    (hQ : 0 < Q) (hm : 0 < m) (hmQ : m≤(5/4)*Q)
    (hρ₁ : ρ≤1/16)
    (hJ₀ : 0≤J) (hJ : J≤1/16)
    (hz : |r/m-1|≤ρ) (hg : |I-J|≤ρ)
    (hP : |P|/m≤ρ/16) (hK : |K|≤ρ/16) :
    let L := (r+P)/(1-I-K)
    let M := m/(1-J)
    1/2≤1-I-K ∧ 0≤L ∧ L≤2*Q ∧ |L/M-1|≤6*ρ := by
  intro L M
  obtain ⟨hzl,hzr⟩ := abs_le.mp hz
  obtain ⟨hgl,hgr⟩ := abs_le.mp hg
  obtain ⟨hKl,hKr⟩ := abs_le.mp hK
  have hd : 1/2≤1-I-K := by linarith
  have hd' : 3/4≤1-I-K := by linarith
  have hdn : 0<1-I-K := by linarith
  have hNum : 0≤r+P := by
    have H := (div_le_iff₀ hm).mp hP
    have Hr : (1-ρ)*m≤r := (le_div_iff₀ hm).mp (by linarith)
    have h := abs_le.mp H
    nlinarith only [Hr,h.1,mul_nonneg hm.le (show 0≤1-ρ-ρ/16 by linarith)]
  have hU : r+P≤(9/8)*m := by
    have H := (abs_le.mp ((div_le_iff₀ hm).mp hP)).2
    have Hr : r≤(1+ρ)*m := (div_le_iff₀ hm).mp (by linarith)
    nlinarith only [Hr,H,mul_nonneg hm.le (show 0≤(9/8:ℝ)-(1+ρ)-ρ/16 by linarith)]
  have hR : |r/m|≤2 := abs_le.mpr ⟨by linarith,by linarith⟩
  refine ⟨hd,div_nonneg hNum hdn.le,?_,?_⟩
  · change (r+P)/(1-I-K)≤2*Q
    apply (div_le_iff₀ hdn).mpr
    have H := mul_le_mul_of_nonneg_left hd' (show 0≤2*Q by positivity)
    linarith
  · have h₁ := effective_proxy_local_omission (P:=P) hm hJ₀ (show J<1 by linarith) hd hR
    change |L/M-r/m|≤_ at h₁
    rw [show L/M-1=(L/M-r/m)+(r/m-1) by ring]
    exact (abs_add_le _ _).trans ((add_le_add h₁ hz).trans (by linarith))

#print axioms effective_proxy_local_box_readout
end
end JSP960.TrueFourCycle
