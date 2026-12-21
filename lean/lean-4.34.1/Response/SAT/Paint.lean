module

public import Response.SAT.FixedEnd
@[expose] public section
open MeasureTheory
noncomputable section
namespace Response.SAT.Green
open ER (Law UnitInterval)
open End

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ ν : Measure X} {ρ : Law} {M N : ChannelLaw}

def part (ν : Measure X) (f : X → X) (w : X → ℝ) := (byWeight ν w).map f

structure Split (μ ν : Measure X) (f g : X → X) (w : X → ℝ) : Prop where
  mf : Measurable f
  mg : Measurable g
  mw : Measurable w
  rng : ∀ x, w x ∈ Set.Icc (0:ℝ) 1
  law : μ = part ν f (fun x => 1-w x) + part ν g w

def pick (f g : X → X) (w F : X → ℝ) (x : X) :=
  (1-w x)*F (f x) + w x*F (g x)

variable {f g : X → X} {w F : X → ℝ}

theorem finite_part [IsFiniteMeasure ν] (f : X → X) (hw : Measurable w)
    (hu : ∀ x, w x ∈ Set.Icc (0:ℝ) 1) : IsFiniteMeasure (part ν f w) := by
  have hi : Integrable w ν :=
    Integrable.of_bound hw.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (hu x).1]; exact (hu x).2)
  have : IsFiniteMeasure (byWeight ν w) := isFiniteMeasure_withDensity_ofReal hi.2
  unfold part
  infer_instance

theorem flip_unit {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) : 1-t ∈ Set.Icc (0:ℝ) 1 :=
  ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩

theorem part_int (hf : Measurable f) (hw : Measurable w) (hn : ∀ x, 0 ≤ w x)
    (hF : Measurable F) (hi : Integrable F (part ν f w)) :
    Integrable (fun x => w x * F (f x)) ν ∧
    (∫ x, w x * F (f x) ∂ν) = ∫ x, F x ∂part ν f w := by
  have hh := hi.comp_measurable hf
  have ht := (integrable_withDensity_iff_integrable_smul' hw.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mp hh
  constructor
  · simpa only [smul_eq_mul,ENNReal.toReal_ofReal (hn _),Function.comp_apply] using ht
  rw [part,integral_map hf.aemeasurable hF.aestronglyMeasurable,weighted _ hw hn]

theorem Split.pull (h : Split μ ν f g w) (hF : Measurable F) (hi : Integrable F μ) :
    Integrable (pick f g w F) ν ∧ (∫ x, pick f g w F x ∂ν) = ∫ x, F x ∂μ := by
  rw [h.law] at hi ⊢
  obtain ⟨hl,hr⟩ := integrable_add_measure.mp hi
  obtain ⟨ha,ha'⟩ := part_int h.mf (show Measurable (fun x => 1-w x) from measurable_const.sub h.mw)
    (fun x => (flip_unit (h.rng x)).1) hF hl
  obtain ⟨hb,hb'⟩ := part_int h.mg h.mw (fun x => (h.rng x).1) hF hr
  refine ⟨ha.add hb,?_⟩
  rw [integral_add_measure hl hr,← ha',← hb',← integral_add ha hb]
  rfl

def pin (x : UnitInterval) (p : Input) : Input := (p.1,x)
def weight (p : Input) := p.2.val

theorem binary_split (hm : Calibrated ρ M) (hn : Calibrated ρ N)
    (hb : ∀ᵐ p ∂M.toMeasure, bit p.2.val) :
    Split M.toMeasure N.toMeasure (pin off) (pin fullValue) weight := by
  have hw : Measurable weight := by unfold weight; fun_prop
  refine ⟨by unfold pin; fun_prop,by unfold pin; fun_prop,hw,fun p => p.2.property,?_⟩
  have := finite_part (ν := N.toMeasure) (pin off) (show Measurable (fun p => 1-weight p) from measurable_const.sub hw)
    (fun p => flip_unit p.2.property)
  have := finite_part (ν := N.toMeasure) (pin fullValue) hw (fun p => p.2.property)
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro F
  have hF : Continuous (fun x => F x) := F.continuous
  have hl : Continuous (fun x : UnitInterval => F (x,off)) := by fun_prop
  have hr : Continuous (fun x : UnitInterval => F (x,fullValue)) := by fun_prop
  rw [integral_add_measure (compact_int hF) (compact_int hF)]
  obtain ⟨_,he⟩ := part_int (show Measurable (pin off) by unfold pin; fun_prop)
    (show Measurable (fun p => 1-weight p) from measurable_const.sub hw) (fun p => (flip_unit p.2.property).1)
    hF.measurable (compact_int (P := part N.toMeasure _ _) hF)
  obtain ⟨_,hf⟩ := part_int (show Measurable (pin fullValue) by unfold pin; fun_prop)
    hw (fun p => p.2.property.1) hF.measurable
    (compact_int (P := part N.toMeasure _ _) hF)
  rw [← he,← hf]
  have h₁ := (hn.line _ hl 1 (-1)).trans (hm.line _ hl 1 (-1)).symm
  have h₂ := (hn _ hr).2.trans (hm _ hr).2.symm
  simp only [neg_one_mul,← sub_eq_add_neg] at h₁
  unfold pin weight
  rw [h₁,h₂,← integral_add (compact_int (by fun_prop)) (compact_int (by fun_prop))]
  apply integral_congr_ae
  filter_upwards [hb] with p hp
  rcases hp with hp|hp
  · have hh : p.2 = off := Subtype.ext hp
    simp [hh,off]
    exact congrArg (fun z => F z) (Prod.ext rfl hh)
  have hh : p.2 = fullValue := Subtype.ext hp
  simp [hh,fullValue]
  exact congrArg (fun z => F z) (Prod.ext rfl hh)
end Response.SAT.Green
