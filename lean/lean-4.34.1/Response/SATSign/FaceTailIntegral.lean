module

public import Response.SATSign.FaceTailPrior
@[expose] public section

namespace Response.SATSign
open Set MeasureTheory

noncomputable def upperNegativeTail {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (v : α→ℝ) (s t : ℕ) : ℝ :=
  let V := ∫ i,(v i)^(s+1+t) ∂μ
  let E := ∫ i,(v i)^(s+1+t)*(1-v i) ∂μ
  min V (min ((41/100:ℝ)*(s:ℝ)*E) ((s:ℝ)*V/((2718/1000:ℝ)*((t:ℝ)+1))))

theorem negativeTail_integral {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (v : α→ℝ) (z : β→ℝ) (Δ : α×β→ℝ) (s t : ℕ)
    (hv : ∀ᵐ i ∂μ,v i∈Ico (0:ℝ) 1) (hz : ∀ᵐ i ∂ν,z i∈Ico (0:ℝ) 1)
    (hV : ∀ k : ℕ,Integrable (fun i=>v i^k) μ)
    (hZ : Integrable (fun i=>z i/(1-z i)) ν)
    (hOdds : (∫ i,z i/(1-z i) ∂ν)≤41/100)
    (hΔ : ∀ᵐ p ∂μ.prod ν,0≤Δ p ∧ Δ p≤(1-z p.2)*(1-tailRatio (v p.1) (z p.2)^s))
    (hQ : Integrable (fun p=>negativeTailPay s t (v p.1) (z p.2) (Δ p)) (μ.prod ν)) :
    0≤(∫ p,negativeTailPay s t (v p.1) (z p.2) (Δ p) ∂μ.prod ν) ∧
    (∫ p,negativeTailPay s t (v p.1) (z p.2) (Δ p) ∂μ.prod ν)≤upperNegativeTail μ v s t := by
  let f : α×β→ℝ := fun p=>negativeTailPay s t (v p.1) (z p.2) (Δ p)
  let V : α→ℝ := fun i=>v i^(s+1+t)
  let E : α→ℝ := fun i=>v i^(s+1+t)*(1-v i)
  let O : β→ℝ := fun j=>z j/(1-z j)
  let c := (s:ℝ)
  let d := c/((2718/1000:ℝ)*((t:ℝ)+1))
  have hEv : Integrable E μ := by
    have he : E=(fun i=>v i^(s+1+t)-v i^(s+1+t+1)) := by
      funext i
      unfold E
      rw [pow_succ]
      ring
    rw [he]
    exact (hV _).sub (hV _)
  have hF : ∀ᵐ p ∂μ.prod ν, 0≤f p ∧ f p≤V p.1 ∧ f p≤(c*E p.1)*O p.2 ∧ f p≤d*V p.1 := by
    have hv' : ∀ᵐ p : α×β ∂μ.prod ν,v p.1∈Ico (0:ℝ) 1 := Measure.quasiMeasurePreserving_fst.ae hv
    have hz' : ∀ᵐ p : α×β ∂μ.prod ν,z p.2∈Ico (0:ℝ) 1 := Measure.quasiMeasurePreserving_snd.ae hz
    filter_upwards [hv',hz',hΔ] with p hp hq hD
    obtain ⟨ha,hb,hc,hd⟩ := negativeTailPay_pointwise hp.1 hp.2 ⟨hq.1,hq.2.le⟩ hq.2 s t hD.1 hD.2
    exact ⟨ha,hb,hc,hd.trans (by unfold d c V; ring_nf; rfl)⟩
  have hNN := integral_nonneg_of_ae (hF.mono fun _ p=>p.1)
  have HA := integral_mono_ae hQ ((hV _).mul_prod (integrable_const (1:ℝ) (μ:=ν)))
    (hF.mono fun p hp=>by simpa only [mul_one] using hp.2.1)
  have HB := integral_mono_ae hQ ((hEv.const_mul c).mul_prod hZ)
    (hF.mono fun p hp=>hp.2.2.1)
  have HC := integral_mono_ae hQ (((hV _).const_mul d).mul_prod (integrable_const (1:ℝ) (μ:=ν)))
    (hF.mono fun p hp=>by simpa only [mul_one] using hp.2.2.2)
  rw [integral_prod_mul V (fun _ : β => (1:ℝ)),integral_const,probReal_univ,one_smul,mul_one] at HA
  rw [integral_prod_mul (fun i=>c*E i) O,integral_const_mul] at HB
  rw [integral_prod_mul (fun i=>d*V i) (fun _ : β => (1:ℝ)),integral_const,probReal_univ,
    one_smul,mul_one,integral_const_mul] at HC
  have hEn : 0≤∫ i,E i ∂μ := integral_nonneg_of_ae (hv.mono fun i hi=>by
    unfold E
    exact mul_nonneg (pow_nonneg hi.1 _) (sub_nonneg.2 hi.2.le))
  have hO := mul_le_mul_of_nonneg_left hOdds (show 0≤c*(∫ i,E i ∂μ) by unfold c; positivity)
  refine ⟨hNN,le_min HA (le_min ?_ ?_)⟩
  · apply HB.trans
    unfold O at *
    nlinarith only [hO]
  · exact HC.trans (by unfold d c V; ring_nf; rfl)

end Response.SATSign
