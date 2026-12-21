module

public import SATReverseCommonForwardBudget
@[expose] public section

noncomputable section
open scoped Classical Topology ENNReal
open Set MeasureTheory Filter
namespace Response.SATModel.ReverseReport

def fixedScalarGap {Ω : Type*} (f : Ω→ℝ) (p : Ω×Ω) : ℝ := |f p.1-f p.2|

theorem fixedScalarGap_range {Ω : Type*} {f : Ω→ℝ} (hf : ∀ x,f x∈Icc 0 1) (p : Ω×Ω) :
    fixedScalarGap f p∈Icc 0 1 := by
  exact ⟨abs_nonneg _,abs_le.mpr ⟨by linarith only [(hf p.1).1,(hf p.2).2],
    by linarith only [(hf p.1).2,(hf p.2).1]⟩⟩

theorem fixedScalarGap_bound {Ω J : Type*} [MeasurableSpace Ω] [MeasurableSpace J]
    [Countable J] [MeasurableSingletonClass J] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {f : Ω→ℝ} (hfM : Measurable f) (hF : ∀ x,f x∈Icc 0 1) {r : Ω→J} (hr : Measurable r)
    (approx : J→ℝ) (ha : ∀ j,approx j∈Icc 0 1) :
    (∫ p,fixedScalarGap f p ∂fixedReportPair μ r) ≤ 2*(∫ x,|f x-approx (r x)| ∂μ) := by
  let ν := fixedReportPair μ r
  let : IsProbabilityMeasure ν := fixedReportPair_probability μ r hr
  let e := fun x => |f x-approx (r x)|
  have heM : Measurable e := continuous_abs.measurable.comp
    (hfM.sub ((measurable_of_countable approx).comp hr))
  have heI : Integrable e μ := (integrable_const (1:ℝ)).mono' heM.aestronglyMeasurable
    (.of_forall fun x => by
      unfold e
      rw [Real.norm_eq_abs,abs_abs]
      exact abs_le.mpr ⟨by linarith only [(hF x).1,(ha (r x)).2],by linarith only [(hF x).2,(ha (r x)).1]⟩)
  have hgM : Measurable (fixedScalarGap f) := continuous_abs.measurable.comp
    ((hfM.comp measurable_fst).sub (hfM.comp measurable_snd))
  have hgI : Integrable (fixedScalarGap f) ν := (integrable_const (1:ℝ)).mono'
    hgM.aestronglyMeasurable (.of_forall fun p => by
      rw [Real.norm_of_nonneg (fixedScalarGap_range hF p).1]
      exact (fixedScalarGap_range hF p).2)
  have hL := fixedReportPair_fst μ r hr
  have hR := fixedReportPair_snd μ r hr
  have h1 : Integrable (fun p : Ω×Ω => e p.1) ν :=
    (integrable_map_measure heM.aestronglyMeasurable measurable_fst.aemeasurable).1 (hL.symm ▸ heI)
  have h2 : Integrable (fun p : Ω×Ω => e p.2) ν :=
    (integrable_map_measure heM.aestronglyMeasurable measurable_snd.aemeasurable).1 (hR.symm ▸ heI)
  have hh : (∫ p,fixedScalarGap f p ∂ν)≤∫ p,e p.1+e p.2 ∂ν := by
    refine integral_mono_ae hgI (h1.add h2) ?_
    filter_upwards [fixedReportPair_same_report μ r hr] with p hp
    have he := abs_sub_le (f p.1) (approx (r p.1)) (f p.2)
    rw [abs_sub_comm (approx (r p.1)),hp] at he
    change |f p.1-f p.2|≤|f p.1-approx (r p.1)|+|f p.2-approx (r p.2)|
    rw [hp]
    exact he
  have he1 : (∫ p : Ω×Ω,e p.1 ∂ν)=∫ x,e x ∂μ := by
    rw [← hL]
    exact (integral_map measurable_fst.aemeasurable heM.aestronglyMeasurable).symm
  have he2 : (∫ p : Ω×Ω,e p.2 ∂ν)=∫ x,e x ∂μ := by
    rw [← hR]
    exact (integral_map measurable_snd.aemeasurable heM.aestronglyMeasurable).symm
  rw [integral_add h1 h2,he1,he2,← two_mul] at hh
  exact hh

theorem fixedPriceVanishes {Ω : Type*} [MeasurableSpace Ω] {R : ℕ→Type}
    [∀ n,MeasurableSpace (R n)] [∀ n, Countable (R n)] [∀ n, MeasurableSingletonClass (R n)]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {f iv : Ω→ℝ}
    (hf : Measurable f) (hF : ∀ x,f x∈Icc 0 1)
    (hInvM : Measurable iv) (hInv : Integrable iv μ) (h18 : Integrable (fun x => (iv x)^18) μ)
    (h0 : ∀ x, 0 ≤ iv x) (r : ∀ n,Ω→R n) (hr : ∀ n,Measurable (r n))
    (approx : ∀ n,R n→ℝ) (hA : ∀ n j,approx n j∈Icc 0 1)
    (hL : Tendsto (fun n => ∫ x,|f x-approx n (r n x)| ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ p,fixedPriceWeight μ iv (r n) p*(fixedScalarGap f p)^2 ∂fixedReportPair μ (r n))
      atTop (𝓝 0) := by
  let ν := fun n => fixedReportPair μ (r n)
  let : ∀ n,IsProbabilityMeasure (ν n) := fun n => fixedReportPair_probability μ (r n) (hr n)
  have M0 : 0≤3*(∫ x,(iv x)^18 ∂μ) := mul_nonneg (by norm_num)
    (integral_nonneg fun x => pow_nonneg (h0 x) _)
  have hM (n : ℕ) := fixedPriceWeight_eighteen μ hInvM hInv h18 h0 (hr n)
  have hWeightM (n : ℕ) : Measurable (fixedPriceWeight μ iv (r n)) :=
    ((stronglyMeasurable_condExp.mono (hr n).comap_le).measurable.comp measurable_fst).mul
      (((hInvM.comp measurable_fst).max (hInvM.comp measurable_snd)).pow_const 8)
  have hWeight0 (n : ℕ) : ∀ᵐ p ∂ν n,0≤fixedPriceWeight μ iv (r n) p := by
    have hm : Measurable (fixedInvMean μ iv (r n)) :=
      (stronglyMeasurable_condExp.mono (hr n).comap_le).measurable
    have hn := fixedInvMean_nonneg μ h0 (r n)
    have hn' : ∀ᵐ x ∂(ν n).map Prod.fst, 0 ≤ fixedInvMean μ iv (r n) x := by
      have he : (ν n).map Prod.fst=μ := fixedReportPair_fst μ _ (hr n)
      rw [he]
      exact hn
    filter_upwards [(ae_map_iff measurable_fst.aemeasurable (measurableSet_le measurable_const hm)).mp hn']
      with p hp
    exact mul_nonneg hp (Even.pow_nonneg (by decide : Even 8) _)
  have hW (n : ℕ) : Integrable (fixedPriceWeight μ iv (r n)) (ν n) := by
    refine ((integrable_const (1:ℝ)).add (hM n).1).mono'
      (hWeightM n).aestronglyMeasurable ?_
    filter_upwards [hWeight0 n] with p hp
    change ‖fixedPriceWeight μ iv (r n) p‖≤1+(fixedPriceWeight μ iv (r n) p)^2
    rw [Real.norm_of_nonneg hp]
    nlinarith only [sq_nonneg (fixedPriceWeight μ iv (r n) p-1/2)]
  have hgM : Measurable (fixedScalarGap f) := continuous_abs.measurable.comp
    ((hf.comp measurable_fst).sub (hf.comp measurable_snd))
  have hgI (n : ℕ) : Integrable (fixedScalarGap f) (ν n) := (integrable_const (1:ℝ)).mono'
    hgM.aestronglyMeasurable (.of_forall fun p => by
      rw [Real.norm_of_nonneg (fixedScalarGap_range hF p).1]
      exact (fixedScalarGap_range hF p).2)
  have hLL := hL.const_mul (2:ℝ)
  simp only [mul_zero] at hLL
  have hGap : Tendsto (fun n => ∫ p,fixedScalarGap f p ∂ν n) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hLL
      (fun n => integral_nonneg fun p => (fixedScalarGap_range hF p).1)
      (fun n => fixedScalarGap_bound μ hf hF (hr n) (approx n) (hA n))
  exact weighted_reader_vanishes ν (fun n => fixedPriceWeight μ iv (r n)) (fun _ => fixedScalarGap f)
    _ M0 hW hgI (fun n => (hM n).1)
    (fun n => (hWeight0 n).mono fun p hp => ⟨hp,(fixedScalarGap_range hF p).1,(fixedScalarGap_range hF p).2⟩)
    (fun n => (hM n).2) hGap

#print axioms fixedScalarGap_bound
#print axioms fixedPriceVanishes
end Response.SATModel.ReverseReport


