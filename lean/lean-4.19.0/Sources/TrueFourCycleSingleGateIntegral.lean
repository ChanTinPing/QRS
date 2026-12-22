module

public import TrueFourCycleSingleGate
public import BookPrivateCavityTape
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
@[expose] public section

/-! The single-gate identity integrated against the real uniform
continuation clock, without treating the disabled graph as independent
across the three roots. -/
namespace JSP960.TrueFourCycle
open TerminalInvariants RemovalProcess RemovalTerminalLaw MeasureTheory Filter Set
noncomputable section
local instance : BEq Edge := instBEqOfDecidableEq
local instance : DecidableEq Offer := Classical.decEq _
local instance (P : Prop) : Decidable P := Classical.propDecidable P

def offSurvival (roster : List Offer) (clock : Offer → ℝ)
    (g : Graph) (e : Edge) (t : ℝ) : ℝ :=
  pind (e ∈ (scan g (openedOrder roster clock t)).1)

def onSurvival (roster : List Offer) (clock : Offer → ℝ)
    (T : Offer) (g : Graph) (e : Edge) (t s : ℝ) : ℝ :=
  pind (e ∈ (scan g (openedOrder (T :: roster) (gateClock clock T s) t)).1)

def offMixedSurvival (roster : List Offer) (clock : Offer → ℝ)
    (T : Offer) (g : Graph) (e : Edge) (t s : ℝ) : ℝ :=
  let o := openedOrder roster clock t
  pind (e ∈ (scan g o).1 ∧ Eligible (scan g (beforeClock clock o s)).1 T)

theorem ae_no_match (μ : Measure ℝ) [NullSingletonClass μ]
    (roster : List Offer) (clock : Offer → ℝ) :
    ∀ᵐ s ∂μ, ∀ u ∈ roster, clock u ≠ s := by
  induction roster with
  | nil => exact Filter.Eventually.of_forall (by simp)
  | cons u us ih =>
    have hu : ∀ᵐ s ∂μ, clock u ≠ s := by
      rw [ae_iff]
      simp [eq_comm]
    filter_upwards [hu,ih] with s hh hs v hv
    rcases List.mem_cons.mp hv with h | h
    · subst v
      exact hh
    · exact hs v h

theorem offMixedSurvival_set (roster : List Offer) (clock : Offer → ℝ)
    (T : Offer) (g : Graph) (e : Edge) (t : ℝ) :
    MeasurableSet {s : ℝ | e ∈ (scan g (openedOrder roster clock t)).1 ∧
      Eligible (scan g (beforeClock clock (openedOrder roster clock t) s)).1 T} :=
  measurable_beforeClock_test clock (openedOrder roster clock t)
    fun past => e ∈ (scan g (openedOrder roster clock t)).1 ∧ Eligible (scan g past).1 T

theorem offMixedSurvival_eq_indicator (roster : List Offer) (clock : Offer → ℝ)
    (T : Offer) (g : Graph) (e : Edge) (t : ℝ) :
    offMixedSurvival roster clock T g e t =
      {s : ℝ | e ∈ (scan g (openedOrder roster clock t)).1 ∧
        Eligible (scan g (beforeClock clock (openedOrder roster clock t) s)).1 T}.indicator
        (fun _ => (1:ℝ)) := by
  funext s
  by_cases h : e ∈ (scan g (openedOrder roster clock t)).1 ∧
        Eligible (scan g (beforeClock clock (openedOrder roster clock t) s)).1 T
  · have hs : s ∈ {s : ℝ | e ∈ (scan g (openedOrder roster clock t)).1 ∧
        Eligible (scan g (beforeClock clock (openedOrder roster clock t) s)).1 T} := h
    rw [Set.indicator_of_mem hs]
    simp [offMixedSurvival,pind,h]
  · have hs : s ∉ {s : ℝ | e ∈ (scan g (openedOrder roster clock t)).1 ∧
        Eligible (scan g (beforeClock clock (openedOrder roster clock t) s)).1 T} := h
    rw [Set.indicator_of_notMem hs]
    simp [offMixedSurvival,pind,h]

/-- Integrating the one-gate mark for any atomless probability law; the
outside array stays fixed and every eligibility condition is physical. -/
theorem integrated_gate_section (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (roster : List Offer) (clock : Offer → ℝ) (T : Offer)
    (g : Graph) (hg : g.Nodup) (hr : roster.Nodup) (hT : T ∉ roster)
    (hi : Set.InjOn clock {u | u ∈ roster})
    {e : Edge} (he : e ∈ T.edges) (t : ℝ) :
    offSurvival roster clock g e t -
        (∫ s, onSurvival roster clock T g e t s ∂μ) =
      ∫ s in Iic t, offMixedSurvival roster clock T g e t s ∂μ := by
  let a := offSurvival roster clock g e t
  let b := onSurvival roster clock T g e t
  let c := (Iic t).indicator (offMixedSurvival roster clock T g e t)
  have hMixed : Integrable (offMixedSurvival roster clock T g e t) μ := by
    rw [offMixedSurvival_eq_indicator]
    exact (integrable_const (1:ℝ)).indicator (offMixedSurvival_set roster clock T g e t)
  have hc : Integrable c μ := hMixed.indicator measurableSet_Iic
  have hPoint : b =ᵐ[μ] (fun s => a - c s) := by
    filter_upwards [ae_no_match μ roster clock] with s hs
    have h := raw_gate_survival_delta roster clock T g hg hr hT hi s t hs he
    dsimp only at h
    have h1 : a - b s = c s := by
      change a - b s = (Iic t).indicator (offMixedSurvival roster clock T g e t) s
      by_cases hst : s ≤ t
      · rw [Set.indicator_of_mem (show s ∈ Iic t from hst)]
        simpa only [hst,true_and,a,b,offSurvival,onSurvival,offMixedSurvival] using h
      · rw [Set.indicator_of_notMem (show s ∉ Iic t from hst)]
        simpa only [hst,pind, false_and, ite_false,a,b,offSurvival,onSurvival] using h
    linarith
  have hbInt : Integrable b μ :=
    (((integrable_const a).sub hc).congr hPoint.symm)
  have hInt : (∫ _ : ℝ, a ∂μ) - (∫ s, b s ∂μ) = ∫ s, c s ∂μ := by
    rw [← integral_sub (integrable_const a) hbInt]
    apply integral_congr_ae
    filter_upwards [hPoint] with s hs
    change b s = a - c s at hs
    change a - b s = c s
    linarith
  rw [integral_const] at hInt
  have hMeasure : μ.real Set.univ = 1 := by simp
  rw [hMeasure,one_smul] at hInt
  rw [show (∫ s, c s ∂μ) = ∫ s in Iic t, offMixedSurvival roster clock T g e t s ∂μ by
    unfold c
    exact integral_indicator measurableSet_Iic] at hInt
  exact hInt

/-- The mixed-time formula with the exact normalization of the true
independent uniform raw clock on `(0,1]`. -/
theorem uniform_gate_section
    (roster : List Offer) (clock : Offer → ℝ) (T : Offer)
    (g : Graph) (hg : g.Nodup) (hr : roster.Nodup) (hT : T ∉ roster)
    (hi : Set.InjOn clock {u | u ∈ roster})
    {e : Edge} (he : e ∈ T.edges) {t : ℝ} (ht : t ≤ 1) :
    offSurvival roster clock g e t -
        (∫ s, onSurvival roster clock T g e t s ∂BookPrivateCavity.clockMeasure) =
      ∫ s in Ioc 0 t, offMixedSurvival roster clock T g e t s := by
  let : NullSingletonClass BookPrivateCavity.clockMeasure := by
    unfold BookPrivateCavity.clockMeasure
    infer_instance
  rw [integrated_gate_section BookPrivateCavity.clockMeasure _ _ _ _ hg hr hT hi he t,
    BookPrivateCavity.clockMeasure, Measure.restrict_restrict measurableSet_Iic]
  have hSet : Iic t ∩ Ioc (0:ℝ) 1 = Ioc 0 t := by
    ext s
    simp only [mem_inter_iff,mem_Iic,mem_Ioc]
    exact ⟨fun ⟨h₁,h₂,_⟩ => ⟨h₂,h₁⟩,fun ⟨h₁,h₂⟩ => ⟨h₂,h₁,h₂.trans ht⟩⟩
  rw [hSet]

end
end JSP960.TrueFourCycle
