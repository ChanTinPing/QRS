module

public import ERReportLateGeometry
public import ERReportNominalPrior
@[expose] public section

/-! Uniform D2 numerical errors, independent of the actual nominal
address and type: shorter-request offset, early/outward relative cost,
and the guard conditioned only on a fixed public type. -/
open scoped Classical Topology BigOperators
open Filter Finset Real Response.ER Response.ER.Profile Response.ERLower.Macro
noncomputable section
namespace Response.ERLower.ReportFixed

theorem earlyDepth_top (l : ℕ) :
    Tendsto (fun i => (earlyPairs l i:ℝ)) atTop atTop := by
  have h := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<19/20)).comp host_top
  apply tendsto_atTop.2
  intro x
  filter_upwards [((tendsto_atTop.1 h) (2*x))] with i hi
  have e := reportEarly_lo l i
  change 2*x ≤ (host i:ℝ)^(19/20:ℝ) at hi
  linarith only [hi,e]

set_option maxHeartbeats 900000 in
theorem late_short_request_uniform (l K : ℕ) :
    ∀ᶠ i in atTop, ∀ j t : ℕ, earlyPairs l i ≤ j*B l → t ≤ K →
    let H := hiddenPairs l i+B l
    let n := j*B l-H-t
    (earlyPairs l i:ℝ)/2 ≤ (n:ℝ) := by
  have h0 : Tendsto (fun i => (1+(B l:ℝ)+K)*reportLateRate i) atTop (𝓝 0) := by
    simpa only [mul_zero] using reportLateRate_zero.const_mul (1+(B l:ℝ)+K)
  filter_upwards [h0.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))] with i hi
  intro j t hj ht
  let S := j*B l
  let H := hiddenPairs l i+B l
  let H₀ := (hiddenPairs l i:ℝ)
  have hz : 1 ≤ H₀ := by
    change (1:ℝ) ≤ (hiddenPairs l i:ℝ)
    exact_mod_cast (hidden_pos l i : 1 ≤ hiddenPairs l i)
  have Sm : 0 < (S:ℝ) := by exact_mod_cast (hidden_pos l i).trans_le ((window_sizes l i).1.trans hj)
  have e : H₀/(S:ℝ) ≤ reportLateRate i := report_outward_scale_bound l i j hj
  have HM : (H:ℝ)+t ≤ (1+(B l:ℝ)+K)*H₀ := by
    have ht' : (t:ℝ) ≤ K := by exact_mod_cast ht
    have hb := mul_le_mul_of_nonneg_left hz (show 0 ≤ (B l:ℝ) by positivity)
    have hK := mul_le_mul_of_nonneg_left hz (show 0 ≤ (K:ℝ) by positivity)
    unfold H
    push_cast
    nlinarith only [hb,hK,ht']
  have half : (H:ℝ)+(t:ℝ) ≤ (S:ℝ)/2 := by
    have hm := mul_le_mul_of_nonneg_left ((div_le_iff₀ Sm).1 e)
      (show 0 ≤ 1+(B l:ℝ)+K by positivity)
    have hc := mul_le_mul_of_nonneg_right hi.le Sm.le
    nlinarith only [HM,hm,hc]
  have N : 2*(H+t) ≤ S := by
    have v : ((2*(H+t):ℕ):ℝ) ≤ S := by push_cast; linarith only [half]
    exact_mod_cast v
  have q : earlyPairs l i ≤ 2*(S-H-t) := by omega
  have E : (earlyPairs l i:ℝ) ≤ ((2*(S-H-t):ℕ):ℝ) := by exact_mod_cast q
  rw [Nat.cast_mul,Nat.cast_ofNat] at E
  change (earlyPairs l i:ℝ)/2 ≤ ((S-H-t:ℕ):ℝ)
  linarith only [E]

def reportOffsetEnvelope (l K : ℕ) (p₀ : ℝ) (i : ℕ) : ℝ :=
  (K:ℝ) / Real.sqrt (((earlyPairs l i:ℝ)/2+1)*p₀)

theorem report_offset_envelope_zero (l K : ℕ) {p₀ : ℝ} (hp : 0 < p₀) :
    Tendsto (reportOffsetEnvelope l K p₀) atTop (𝓝 0) := by
  have h : Tendsto (fun i => ((earlyPairs l i:ℝ)/2+1)*p₀) atTop atTop := by
    apply tendsto_atTop.2
    intro x
    filter_upwards [(tendsto_atTop.1 (earlyDepth_top l)) (2*(x/p₀-1))] with i hi
    exact (div_le_iff₀ hp).1 (by linarith only [hi] : x/p₀ ≤ (earlyPairs l i:ℝ)/2+1)
  unfold reportOffsetEnvelope
  have q := (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp h)).const_mul (K:ℝ)
  simpa only [mul_zero,Function.comp_apply,← div_eq_mul_inv] using q

theorem report_offset_under_late_size (l K i n t : ℕ) {p₀ : ℝ} (h : (earlyPairs l i:ℝ)/2 ≤ n)
    (ht : t ≤ K) (hp : 0 < p₀) :
    (t:ℝ) / Real.sqrt (((n:ℝ)+1)*p₀) ≤ reportOffsetEnvelope l K p₀ i := by
  unfold reportOffsetEnvelope
  have pos : 0 < Real.sqrt (((earlyPairs l i:ℝ)/2+1)*p₀) := by positivity
  have hz : Real.sqrt (((earlyPairs l i:ℝ)/2+1)*p₀) ≤ Real.sqrt (((n:ℝ)+1)*p₀) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (by linarith only [h]) hp.le)
  exact (div_le_div_of_nonneg_right (by exact_mod_cast ht) (pos.trans_le hz).le).trans
    (div_le_div_of_nonneg_left (by positivity) pos hz)

theorem named_outward_charge_budget {δ ε : ℝ} (hδ : 0 ≤ δ) (h : δ ≤ ε) (he : ε ≤ 1/2) :
    4*ε + 2*((δ+ε)/(1-δ)) ≤ 12*ε := by
  have den : 0 < 1-δ := by linarith only [h,he]
  have hn : 0 ≤ ε := hδ.trans h
  have frac : (δ+ε)/(1-δ) ≤ 4*ε := by
    apply (div_le_iff₀ den).2
    have ht := mul_le_mul_of_nonneg_left (show (1/2:ℝ)≤1-δ by linarith only [h,he])
      (show 0≤4*ε by positivity)
    linarith only [h,ht]
  linarith only [frac]

end Response.ERLower.ReportFixed

#print axioms Response.ERLower.ReportFixed.late_short_request_uniform
#print axioms Response.ERLower.ReportFixed.report_offset_envelope_zero
#print axioms Response.ERLower.ReportFixed.named_outward_charge_budget
