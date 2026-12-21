module

public import Response.SAT.Op
@[expose] public section
open MeasureTheory Real
noncomputable section
namespace Response.SAT
open ER (Law UnitInterval)
variable {ρ σ : Law} {μ ν : ChannelLaw}
variable {f : UnitInterval → UnitInterval → UnitInterval}

theorem calibrated_pair (hm : Calibrated ρ μ) (hn : Calibrated σ ν)
    (hf : Continuous (Function.uncurry f)) (ha : AffinePair f)
    {g : Input → ℝ} (hg : Continuous g) :
    (∫ p, (f p.1.2 p.2.2).val * g (p.1.1,p.2.1) ∂coupled μ ν) =
      ∫ p, (f p.1 p.2).val * g p ∂independent ρ σ := by
  have h1 : Continuous (fun p : Input × Input =>
      (f p.1.2 p.2.2).val * g (p.1.1,p.2.1)) :=
    (continuous_subtypeVal.comp (hf.comp (continuous_fst.snd.prodMk continuous_snd.snd))).mul
      (hg.comp (continuous_fst.fst.prodMk continuous_snd.fst))
  have h2 : Continuous (fun p : Input × UnitInterval =>
      (f p.1.2 p.2).val * g (p.1.1,p.2)) :=
    (continuous_subtypeVal.comp (hf.comp (continuous_fst.snd.prodMk continuous_snd))).mul
      (hg.comp (continuous_fst.fst.prodMk continuous_snd))
  have h3 : Continuous (fun p : Input => (f p.1 p.2).val * g p) :=
    (continuous_subtypeVal.comp hf).mul hg
  unfold coupled independent
  rw [integral_prod _ (compact_int h1),integral_prod_symm _ (compact_int h3)]
  trans ∫ p, ∫ y, (f p.2 y).val * g (p.1,y) ∂σ.toMeasure ∂μ.toMeasure
  · apply integral_congr_ae
    filter_upwards with p
    obtain ⟨a,b,hb⟩ := ha.2 p.2
    simp only [hb]
    exact hn.line (fun y => g (p.1,y)) (by fun_prop) a b
  have hh := integral_integral_swap (μ := μ.toMeasure) (ν := σ.toMeasure)
    (f := fun p y => (f p.2 y).val * g (p.1,y)) (compact_int h2)
  apply hh.trans
  apply integral_congr_ae
  filter_upwards with y
  obtain ⟨a,b,hb⟩ := ha.1 y
  simp only [hb]
  exact hm.line (fun x => g (x,y)) (by fun_prop) a b

theorem Calibrated.push (hm : Calibrated ρ μ) (hn : Calibrated σ ν)
    (hf : Continuous (Function.uncurry f)) (ha : AffinePair f) :
    Calibrated (pushScalar hf ρ σ) (pushPair hf μ ν) := by
  intro g hg
  have hv : Continuous (fun p : Input => g p.1) := by fun_prop
  have hw : Continuous (fun p : Input => p.2.val*g p.1) := by fun_prop
  have hx : Continuous (fun x : UnitInterval => x.val*g x) := by fun_prop
  have hn1 : (pushPair hf μ ν).toMeasure = (coupled μ ν).map (pairWith f) := rfl
  have hn2 : (pushScalar hf ρ σ).toMeasure = (independent ρ σ).map (Function.uncurry f) := rfl
  rw [hn1,hn2]
  rw [integral_map (pair_cont hf).measurable.aemeasurable hv.aestronglyMeasurable,
    integral_map hf.measurable.aemeasurable hg.aestronglyMeasurable,
    integral_map (pair_cont hf).measurable.aemeasurable hw.aestronglyMeasurable,
    integral_map hf.measurable.aemeasurable hx.aestronglyMeasurable]
  refine ⟨?_,calibrated_pair hm hn hf ha (hg.comp hf)⟩
  let k := fun _ _ : UnitInterval => (⟨1,by simp⟩ : UnitInterval)
  have hk : Continuous (Function.uncurry k) := continuous_const
  have ha' : AffinePair k :=
    ⟨fun _ => ⟨1,0,fun _ => by simp [k]⟩, fun _ => ⟨1,0,fun _ => by simp [k]⟩⟩
  simpa only [k,one_mul,Function.comp_apply,Function.uncurry,pairWith] using calibrated_pair hm hn hk ha' (hg.comp hf)
end Response.SAT
