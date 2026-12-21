module

public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Tactic.Linarith
@[expose] public section

/-! Positive-atom/complement bridge for ONE fixed normalized
discrete window. This does not construct a window law, prove physical
matching convergence, or transport an unbounded information functional. -/

noncomputable section
open scoped BigOperators ENNReal Topology
open Finset Filter MeasureTheory Set

namespace Response.SATModel.CensusReturn

variable {Ω : Type} [MeasurableSpace Ω] [MeasurableSingletonClass Ω]

/-- The one-sided loss of mass on an event is bounded by the target law's
omitted mass and the absolute discrepancies at the retained atoms. -/
theorem fixedWindow_deficit_le
    (q p : Measure Ω) [IsProbabilityMeasure q] [IsProbabilityMeasure p]
    (F : Finset Ω) (E : Set Ω) :
    q.real E - p.real E ≤ q.real (↑F : Set Ω)ᶜ +
      ∑ x ∈ F, |p.real {x} - q.real {x}| := by
  classical
  let H := F.filter (fun x => x ∈ E)
  have hH₁ : (↑H : Set Ω) ⊆ E := by
    intro x hx
    exact (Finset.mem_filter.mp (show x ∈ H from hx)).2
  have hH₂ : E ⊆ (↑H : Set Ω) ∪ (↑F : Set Ω)ᶜ := by
    intro x hx
    by_cases h : x ∈ F
    · exact Or.inl (Finset.mem_filter.mpr ⟨h,hx⟩)
    · exact Or.inr h
  have hm₁ : q.real E ≤ q.real (↑H : Set Ω) + q.real (↑F : Set Ω)ᶜ :=
    (measureReal_mono hH₂).trans (measureReal_union_le _ _)
  have hm₂ : p.real (↑H : Set Ω) ≤ p.real E := measureReal_mono hH₁
  have hs : q.real (↑H : Set Ω) - p.real (↑H : Set Ω) ≤
      ∑ x ∈ F, |p.real {x} - q.real {x}| := by
    rw [← sum_measureReal_singleton H (μ := q),
      ← sum_measureReal_singleton H (μ := p), ← Finset.sum_sub_distrib]
    exact (Finset.sum_le_sum (fun x _ => by
      simpa only [neg_sub] using (neg_le_abs (p.real {x} - q.real {x})))).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun _ _ _ => abs_nonneg _))
  linarith

/-- The finite witness can be restricted to the positive atoms of the
normalized countable target. No hypothesis is needed on its null atoms. -/
theorem exists_positive_window_witness [Countable Ω]
    (q : Measure Ω) [IsProbabilityMeasure q] {η : ℝ} (hη : 0 < η) :
    ∃ F : Finset Ω, (∀ x ∈ F, 0 < q.real {x}) ∧ q.real (↑F : Set Ω)ᶜ < η := by
  classical
  have htotal : (∑' x : Ω, q {x}) = 1 := by
    simpa only [Set.indicator_univ, measure_univ] using
      (q.tsum_indicator_apply_singleton Set.univ MeasurableSet.univ)
  have hlim : Tendsto (fun F : Finset Ω => q.real (↑F : Set Ω)) atTop (𝓝 1) := by
    have hmass : Tendsto (fun F : Finset Ω => q (↑F : Set Ω)) atTop (𝓝 1) := by
      have hsum := ((CompleteLattice.summable (α := ℝ≥0∞)) : Summable (fun x : Ω => q {x})).hasSum
      rw [htotal] at hsum
      change Tendsto (fun F : Finset Ω => ∑ x ∈ F, q {x}) atTop (𝓝 1) at hsum
      simpa only [sum_measure_singleton] using hsum
    simpa only [Function.comp_def, Measure.real, ENNReal.toReal_one] using
      (ENNReal.continuousAt_toReal ENNReal.one_ne_top).tendsto.comp hmass
  have hev : ∀ᶠ F : Finset Ω in atTop, 1 - η < q.real (↑F : Set Ω) :=
    (tendsto_order.1 hlim).1 _ (by linarith)
  obtain ⟨F,hF⟩ := hev.exists
  let G := F.filter (fun x => 0 < q.real {x})
  have hEq : q.real (↑G : Set Ω) = q.real (↑F : Set Ω) := by
    rw [← sum_measureReal_singleton G (μ := q), ← sum_measureReal_singleton F (μ := q)]
    exact Finset.sum_subset (Finset.filter_subset _ _) (fun x hx hxG => by
      have hn : ¬ 0 < q.real {x} := fun hp => hxG (Finset.mem_filter.mpr ⟨hx,hp⟩)
      exact le_antisymm (le_of_not_gt hn) measureReal_nonneg)
  refine ⟨G,fun x hx => (Finset.mem_filter.mp hx).2,?_⟩
  rw [measureReal_compl G.finite_toSet.measurableSet, hEq]
  have hu : q.real Set.univ = 1 := by
    rw [Measure.real,measure_univ,ENNReal.toReal_one]
  linarith

/-- A uniform bound over all measurable events of the SAME window
(and hence convergence in probability-TV convention with supremal
event difference). Only positive limiting joint atom reads are needed. -/
theorem fixedWindow_events_of_positive_atoms [Countable Ω]
    (q : Measure Ω) (p : ℕ → Measure Ω) [IsProbabilityMeasure q]
    [∀ n : ℕ, IsProbabilityMeasure (p n)]
    (hAtom : ∀ x : Ω, 0 < q.real {x} →
      Tendsto (fun n => (p n).real {x}) atTop (𝓝 (q.real {x})))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ E : Set Ω, MeasurableSet E →
      |(p n).real E - q.real E| < ε := by
  classical
  obtain ⟨F,hpos,hF⟩ := exists_positive_window_witness q (show 0 < ε/2 by linarith)
  have hl : Tendsto (fun n : ℕ => ∑ x ∈ F, |(p n).real {x} - q.real {x}|)
      atTop (𝓝 0) := by
    have hs := tendsto_finsetSum F (fun x hx => ((hAtom x (hpos x hx)).sub
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => q.real {x}) atTop
        (𝓝 (q.real {x})))).abs)
    simpa only [sub_self,abs_zero,Finset.sum_const_zero] using hs
  have he := (tendsto_order.1 hl).2 (ε/2) (show 0 < ε/2 by linarith)
  filter_upwards [he] with n hn E hE
  have h₁ := fixedWindow_deficit_le q (p n) F E
  have h₂ := fixedWindow_deficit_le q (p n) F Eᶜ
  have hq : q.real Set.univ = 1 := by
    rw [Measure.real,measure_univ,ENNReal.toReal_one]
  have hp : (p n).real Set.univ = 1 := by
    rw [Measure.real,measure_univ,ENNReal.toReal_one]
  rw [measureReal_compl hE,measureReal_compl hE,hq,hp] at h₂
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

#print axioms Response.SATModel.CensusReturn.fixedWindow_deficit_le
#print axioms Response.SATModel.CensusReturn.exists_positive_window_witness
#print axioms Response.SATModel.CensusReturn.fixedWindow_events_of_positive_atoms

end Response.SATModel.CensusReturn
