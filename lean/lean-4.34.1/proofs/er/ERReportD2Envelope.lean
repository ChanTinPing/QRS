module

public import ERReportD2Rates
public import ERReportActualBandUniform
@[expose] public section

/-! Label-preserving D2 budgets vanish together for every physical
nomination in the late telescope, without paying for a rare root
more than once. -/
open scoped Classical Topology BigOperators
open Filter Finset Real Response.ER Response.ER.Profile Response.ERLower.Macro
noncomputable section
namespace Response.ERLower.ReportFixed

variable {A : Type} [Fintype A] {d : ℝ} (hd : 0 < d)

def actualPinEditEnvelope (K i : ℕ) : ℝ :=
  2*((K:ℝ)+1)*((host i:ℝ)^(9/20:ℝ))⁻¹

theorem actual_pin_edit_envelope_zero (K : ℕ) :
    Tendsto (actualPinEditEnvelope K) atTop (𝓝 0) := by
  unfold actualPinEditEnvelope
  have h := ((tendsto_inv_atTop_zero.comp
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<9/20)).comp host_top))).const_mul (2*((K:ℝ)+1))
  simpa only [mul_zero,Function.comp_apply] using h

theorem actual_pin_edit_under_late {l K i j t : ℕ}
    (hj : earlyPairs l i ≤ j*B l) (ht : t ≤ K) :
    2*(reportPinDepth i:ℝ)*(t+1:ℕ) / ((2*(j*B l):ℕ):ℝ) ≤ actualPinEditEnvelope K i := by
  unfold actualPinEditEnvelope
  have h : (reportPinDepth i:ℝ)/((2*(j*B l):ℕ):ℝ) ≤ ((host i:ℝ)^(9/20:ℝ))⁻¹ := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using report_pin_edit_bound l i j hj
  have tK : ((t+1:ℕ):ℝ) ≤ (K:ℝ)+1 := by exact_mod_cast (Nat.add_le_add_right ht 1)
  rw [show 2*(reportPinDepth i:ℝ)*(↑(t+1):ℝ)/((2*(j*B l):ℕ):ℝ) =
      (2*(↑(t+1):ℝ)) * ((reportPinDepth i:ℝ)/((2*(j*B l):ℕ):ℝ)) by ring]
  exact mul_le_mul (mul_le_mul_of_nonneg_left tK (by norm_num)) h (by positivity) (by positivity)

def actualD2Envelope (l K : ℕ) (p₀ : ℝ) (i : ℕ) : ℝ :=
  12*reportStageEpsBound l K p₀ i + 4*lossTail A i/actualPublicDegreeFloor hd l +
    reportOffsetEnvelope l K p₀ i + actualPinEditEnvelope K i

theorem actual_d2_envelope_zero (l K : ℕ) {p₀ : ℝ} (hp : 0 < p₀) :
    Tendsto (actualD2Envelope (A:=A) hd l K p₀) atTop (𝓝 0) := by
  unfold actualD2Envelope
  have h₁ := (reportStageEps_zero l K p₀).const_mul 12
  have hz : Tendsto (lossTail A) atTop (𝓝 0) := by simpa only [pow_zero,one_mul] using loss_rapid A 0
  have h₂ := (hz.const_mul 4).div_const (actualPublicDegreeFloor hd l)
  have h₃ := report_offset_envelope_zero l K hp
  have h₄ := actual_pin_edit_envelope_zero K
  simpa only [mul_zero,zero_div,zero_add] using ((h₁.add h₂).add h₃).add h₄

theorem actual_d2_budget_collect
    {l K i n t j : ℕ} {p₀ ε δ ζ P₁ P₂ : ℝ} (hp : 0 < p₀)
    (hj : earlyPairs l i ≤ j*B l) (ht : t ≤ K)
    (hn : (earlyPairs l i:ℝ)/2 ≤ n)
    (hδ : 0 ≤ δ) (dε : δ ≤ ε) (hee : ε ≤ 1/2)
    (he : ε ≤ reportStageEpsBound l K p₀ i)
    (hζ : ζ ≤ 2*(reportPinDepth i:ℝ)*(t+1:ℕ)/((2*(j*B l):ℕ):ℝ))
    (h₁ : P₁ ≤ lossTail A i / actualPublicDegreeFloor hd l)
    (h₂ : P₂ ≤ lossTail A i / actualPublicDegreeFloor hd l) :
    4*ε+2*P₁+(t:ℝ)/Real.sqrt (((n:ℝ)+1)*p₀)+ζ+
      2*((δ+ε)/(1-δ))+2*P₂ ≤ actualD2Envelope (A:=A) hd l K p₀ i := by
  have hrel := named_outward_charge_budget hδ dε hee
  have off := report_offset_under_late_size l K i n t hn ht hp
  have pins := hζ.trans (actual_pin_edit_under_late hj ht)
  unfold actualD2Envelope
  rw [mul_div_assoc]
  linarith only [hrel,off,pins,he,h₁,h₂]

end Response.ERLower.ReportFixed

#print axioms Response.ERLower.ReportFixed.actual_d2_envelope_zero
#print axioms Response.ERLower.ReportFixed.actual_d2_budget_collect
