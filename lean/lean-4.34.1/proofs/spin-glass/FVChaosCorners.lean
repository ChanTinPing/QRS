module

public import FVExterior
public import Mathlib.MeasureTheory.Measure.MeasuredSets
public import Mathlib.MeasureTheory.Constructions.ProjectiveFamilyContent
@[expose] public section

/-!
# Four corners in any positive-probability event

Every sufficiently remote pair of coordinates admits two distinct
values each, with the other coordinates held fixed, such that all four
configurations lie in the event. The one-coordinate law can have atoms.
-/

namespace FVChaos
open MeasureTheory Filter FVExterior
open InfiniteExterior (Ω)
open scoped ENNReal symmDiff Topology
noncomputable section

variable {ν : Measure ℝ} [IsProbabilityMeasure ν]
section
variable {I : Type} [DecidableEq I]
variable (P : I → Measure ℝ) [∀ i, IsProbabilityMeasure (P i)]

private def replace (i : I) (p : (I → ℝ) × ℝ) := Function.update p.1 i p.2

private theorem replace_meas (i : I) : Measurable (replace i) := by
  refine Measurable.of_eval fun j => ?_
  by_cases h : j = i
  · subst j
    simp only [replace, Function.update_self]
    exact measurable_snd
  · simp only [replace, Function.update_of_ne h]
    exact (measurable_pi_apply j).comp measurable_fst

private theorem replace_mem {i : I} {s : Finset I} (hi : i ∉ s) (t : I → Set ℝ)
    (p : (I → ℝ) × ℝ) :
    replace i p ∈ (s : Set I).pi t ↔ p.1 ∈ (s : Set I).pi t := by
  simp only [Set.mem_pi, Finset.mem_coe]
  apply forall_congr'
  intro j
  apply forall_congr'
  intro hj
  rw [replace, Function.update_of_ne (show j ≠ i from fun h => hi (h ▸ hj))]

private theorem replace_law (i : I) :
    MeasurePreserving (replace i) ((Measure.infinitePi P).prod (P i))
      (Measure.infinitePi P) := by
  refine ⟨replace_meas i, Measure.eq_infinitePi P ?_⟩
  intro s t ht
  rw [Measure.map_apply (replace_meas i) (.pi s.countable_toSet (fun k hk => ht k hk))]
  by_cases hi : i ∈ s
  · have h : replace i ⁻¹' ((s : Set I).pi t) =
        ((s.erase i : Finset I) : Set I).pi t ×ˢ t i := by
      ext p
      simp only [Set.mem_preimage, Set.mem_prod]
      rw [← replace_mem (Finset.notMem_erase i s) t p]
      simp only [Set.mem_pi, Finset.mem_coe, Finset.mem_erase]
      constructor
      · intro hp
        exact ⟨fun k hk => hp k hk.2, by simpa [replace] using hp i hi⟩
      · rintro ⟨hp, hpi⟩ k hk
        by_cases hki : k = i
        · subst k
          simpa [replace] using hpi
        · exact hp k ⟨hki, hk⟩
    rw [h, Measure.prod_prod, Measure.infinitePi_pi _
      (fun k hk => ht k (Finset.mem_of_mem_erase hk))]
    exact Finset.prod_erase_mul _ _ hi
  · have h : replace i ⁻¹' ((s : Set I).pi t) =
        ((s : Set I).pi t) ×ˢ Set.univ := by
      ext p
      simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ, and_true, replace_mem hi]
    rw [h, Measure.prod_prod, measure_univ, mul_one, Measure.infinitePi_pi _ ht]

end

private theorem spread (hi : Integrable id ν) (hm : (∫ x, x ∂ν) = 0) (hv : 0 < ∫ x, x^2 ∂ν) :
    ∃ d : ℝ≥0∞, 0 < d ∧ d ≤ 1 ∧ ∀ x : ℝ, d ≤ ν {a | x ≠ a} := by
  have hn : ¬ (∀ᵐ x ∂ν, x = (0 : ℝ)) := by
    intro h
    have he : (∫ x, x^2 ∂ν) = 0 := by
      rw [← integral_zero ℝ ℝ]
      apply integral_congr_ae
      filter_upwards [h] with x hx
      simp [hx]
    exact hv.ne' he
  have hl : 0 < ν {x | x < 0} := by
    by_contra! h
    have h' : ∀ᵐ x ∂ν, 0 ≤ x := by
      rw [ae_iff]
      simpa using le_bot_iff.mp h
    exact hn ((integral_eq_zero_iff_of_nonneg_ae h' hi).mp hm)
  have hr : 0 < ν {x | 0 < x} := by
    by_contra! h
    have h' : ∀ᵐ x ∂ν, 0 ≤ -x := by
      rw [ae_iff]
      simpa using le_bot_iff.mp h
    have hz := (integral_eq_zero_iff_of_nonneg_ae h' hi.neg).mp (by rw [integral_neg, hm, neg_zero])
    exact hn (hz.mono fun x hx => neg_eq_zero.mp hx)
  refine ⟨min (ν {x | x < 0}) (ν {x | 0 < x}), lt_min hl hr,
    (min_le_left _ _).trans (prob_le_one), ?_⟩
  intro x
  rcases le_total 0 x with h|h
  · exact (min_le_left _ _).trans (measure_mono (fun a ha => (lt_of_lt_of_le ha h).ne'))
  · exact (min_le_right _ _).trans (measure_mono (fun a ha => (lt_of_le_of_lt h ha).ne))

private theorem fresh {X : Type} [MeasurableSpace X] {m : Measure X} [IsProbabilityMeasure m]
    {E : Set X} (he : MeasurableSet E) {d : ℝ≥0∞} (hd : ∀ x : ℝ, d ≤ ν {a | x ≠ a})
    {f : X → ℝ} (hf : Measurable f) :
    MeasurableSet {x : X × ℝ | x.1 ∈ E ∧ f x.1 ≠ x.2} ∧
    d * m E ≤ m.prod ν {x : X × ℝ | x.1 ∈ E ∧ f x.1 ≠ x.2} := by
  have h : MeasurableSet {x : X × ℝ | x.1 ∈ E ∧ f x.1 ≠ x.2} :=
    (he.preimage measurable_fst).inter (measurableSet_eq_fun (hf.comp measurable_fst)
      measurable_snd).compl
  refine ⟨h,?_⟩
  rw [Measure.prod_apply h, ← lintegral_indicator_one he, ← lintegral_const_mul _ (by fun_prop)]
  refine lintegral_mono fun x => ?_
  by_cases hx : x ∈ E
  · simpa only [Set.indicator_of_mem hx, Pi.one_apply, mul_one, Set.preimage_ofPred_eq,
      hx, true_and] using hd (f x)
  · simp [hx]

private theorem approx {E : Set Ω} (he : MeasurableSet E) {ε : ℝ} (hε : 0 < ε) :
    ∃ C ∈ measurableCylinders (fun _ : Key => ℝ), (μ ν).real (C ∆ E) < ε := by
  have hu : ∃ D : Set (Set Ω), D.Countable ∧ D ⊆ measurableCylinders (fun _ : Key => ℝ) ∧
      μ ν (⋃₀ D)ᶜ = 0 :=
    ⟨{Set.univ}, Set.countable_singleton _, Set.singleton_subset_iff.mpr
      (univ_mem_measurableCylinders _), by simp⟩
  obtain ⟨C,hC,h⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing
    isSetRing_measurableCylinders hu generateFrom_measurableCylinders.symm he
    (ENNReal.ofReal_pos.mpr hε)
  exact ⟨C,hC,((ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr
    h).trans_eq (ENNReal.toReal_ofReal hε.le)⟩

omit [IsProbabilityMeasure ν] in
private theorem four_bound {X : Type} [MeasurableSpace X] {m : Measure X}
    [IsProbabilityMeasure m] {S : Set X} {E C : Set Ω} (he : MeasurableSet E)
    (hc : MeasurableSet C) {f g h k : X → Ω}
    (hf : MeasurePreserving f m (μ ν)) (hg : MeasurePreserving g m (μ ν))
    (hh : MeasurePreserving h m (μ ν)) (hk : MeasurePreserving k m (μ ν))
    (hfix : ∀ x, f x ∈ C → g x ∈ C ∧ h x ∈ C ∧ k x ∈ C)
    (hs : ∀ x ∈ S, f x ∈ E) (hm : 4 * (μ ν).real (C ∆ E) < m.real S) :
    ∃ x ∈ S, f x ∈ E ∧ g x ∈ E ∧ h x ∈ E ∧ k x ∈ E := by
  by_contra! hn
  let B := C ∆ E
  have sub : S ⊆ (f ⁻¹' B ∪ g ⁻¹' B) ∪ (h ⁻¹' B ∪ k ⁻¹' B) := by
    intro x hx
    have hx' := hs x hx
    by_cases ht : f x ∈ C
    · obtain ⟨a,b,c⟩ := hfix x ht
      by_cases ha : g x ∈ E
      · by_cases hb : h x ∈ E
        · exact Or.inr (Or.inr (Set.mem_symmDiff.mpr (Or.inl ⟨c, hn x hx hx' ha hb⟩)))
        · exact Or.inr (Or.inl (Set.mem_symmDiff.mpr (Or.inl ⟨b,hb⟩)))
      · exact Or.inl (Or.inr (Set.mem_symmDiff.mpr (Or.inl ⟨a,ha⟩)))
    · exact Or.inl (Or.inl (Set.mem_symmDiff.mpr (Or.inr ⟨hx',ht⟩)))
  have hp {u : X → Ω} (hu : MeasurePreserving u m (μ ν)) :
      m.real (u ⁻¹' B) = (μ ν).real B := by
    simp only [measureReal_def, hu.measure_preimage (hc.symmDiff he).nullMeasurableSet,
      B]
  have hb := (measureReal_mono sub (measure_ne_top m _)).trans ((measureReal_union_le _ _).trans
    (add_le_add (measureReal_union_le _ _) (measureReal_union_le _ _)))
  rw [hp hf,hp hg,hp hh,hp hk] at hb
  unfold B at hb
  linarith

/-- A positive event contains a nondegenerate rectangle in any two
coordinates outside some finite set. -/
theorem four_corners (hi : Integrable id ν) (hm : (∫ x, x ∂ν) = 0) (hv : 0 < ∫ x, x^2 ∂ν)
    {E : Set Ω} (he : MeasurableSet E) (hp : μ ν E ≠ 0) :
    ∃ F : Finset Key, ∀ i ∉ F, ∀ j ∉ F, ∃ x ∈ E, ∃ a b : ℝ,
      x i ≠ a ∧ x j ≠ b ∧ Function.update x i a ∈ E ∧ Function.update x j b ∈ E ∧
      Function.update (Function.update x i a) j b ∈ E := by
  obtain ⟨d,hd,hd',hspread⟩ := spread hi hm hv
  have hd₁ : d ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hd'
  let c := d * (d * μ ν E)
  have hc : 0 < c.toReal := ENNReal.toReal_pos (by unfold c; positivity)
    (ENNReal.mul_ne_top hd₁ (ENNReal.mul_ne_top hd₁ (measure_ne_top _ _)))
  obtain ⟨C,hC,hsmall⟩ := approx (ν := ν) he (show 0 < c.toReal / 5 by positivity)
  have hmeas := MeasurableSet.of_mem_measurableCylinders hC
  obtain ⟨F,U,_,heq⟩ := (mem_measurableCylinders _).mp hC
  refine ⟨F, ?_⟩
  intro i hiF j hjF
  have fix (x : Ω) (e : Key) (a : ℝ) (he : e ∉ F) (hx : x ∈ C) :
      Function.update x e a ∈ C := by
    have h : F.restrict (Function.update x e a) = F.restrict x :=
      funext fun t => by
        change Function.update x e a t.val = x t.val
        rw [Function.update_of_ne (show t.val ≠ e from fun h => he (h ▸ t.property))]
    rw [heq,mem_cylinder,h]
    rwa [heq,mem_cylinder] at hx
  let m := ((μ ν).prod ν).prod ν
  let S := {p : (Ω × ℝ) × ℝ | (p.1.1 ∈ E ∧ p.1.1 i ≠ p.1.2) ∧ p.1.1 j ≠ p.2}
  have hmS : c ≤ m S := by
    obtain ⟨h₁,h₂⟩ := fresh (m := μ ν) he hspread (measurable_pi_apply i)
    exact (mul_le_mul_right h₂ d).trans
      (fresh h₁ hspread ((measurable_pi_apply j).comp measurable_fst)).2
  have hmS' : 4 * (μ ν).real (C ∆ E) < m.real S :=
    lt_of_lt_of_le (show 4 * (μ ν).real (C ∆ E) < c.toReal by linarith)
      (ENNReal.toReal_mono (measure_ne_top _ _) hmS)
  have h0 : MeasurePreserving Prod.fst ((μ ν).prod ν) (μ ν) := measurePreserving_fst
  have h1 : MeasurePreserving (replace i) ((μ ν).prod ν) (μ ν) :=
    replace_law (fun _ : Key => ν) i
  have h2 : MeasurePreserving (replace j) ((μ ν).prod ν) (μ ν) :=
    replace_law (fun _ : Key => ν) j
  obtain ⟨⟨⟨x,a⟩,b⟩,hx,hx₀,hx₁,hx₂,hx₃⟩ :=
    four_bound (m := m) (S := S) he hmeas (h0.comp measurePreserving_fst)
      (h1.comp measurePreserving_fst) (h2.comp (h0.prod (MeasurePreserving.id ν)))
      (h2.comp (h1.prod (MeasurePreserving.id ν))) (fun _ h => ⟨fix _ i _ hiF h,
        fix _ j _ hjF h, fix _ j _ hjF (fix _ i _ hiF h)⟩) (fun _ h => h.1.1) hmS'
  exact ⟨x,hx₀,a,b,hx.1.2,hx.2,hx₁,hx₂,hx₃⟩

end
end FVChaos
