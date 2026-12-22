module

public import BookPrivateCavitySameMStaticTrueDegreeGateWalks
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset MeasureTheory Set JSP960.BookJointSurvival JSP960.PriorityClockLaw
open scoped BigOperators ENNReal Classical
noncomputable section
variable {I : Type*} [Fintype I]

theorem degree_gate_strict_walk_probability (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (P : List I) (hn : P.Nodup) :
    JSP960.PriorityClockLaw.clockMeasure μ {x : I→ℝ | StrictMono (x ∘ P.get)} =
      (P.length.factorial:ℝ≥0∞)⁻¹ := by
  let emb : Fin P.length ↪ I := ⟨P.get,List.nodup_iff_injective_get.mp hn⟩
  exact ordered_path_probability μ emb

theorem degree_gate_walk_raw_union (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (adj : I→Finset I) (R : Finset I) (B : ℕ) (hAdj : ∀ u,(adj u).card≤B) (d : ℕ) :
    JSP960.PriorityClockLaw.clockMeasure μ {x : I→ℝ | ∃ P∈degreeGateEndingWalks adj R d,StrictMono (x ∘ P.get)} ≤
      ((R.card*B^d:ℕ):ℝ≥0∞)*((d+1).factorial:ℝ≥0∞)⁻¹ := by
  let W := (degreeGateEndingWalks adj R d).filter List.Nodup
  have hIncl : {x : I→ℝ | ∃ P∈degreeGateEndingWalks adj R d,StrictMono (x ∘ P.get)} ⊆
      ⋃ P∈W,{x : I→ℝ | StrictMono (x ∘ P.get)} := by
    intro x hx
    obtain ⟨P,hW,hS⟩ := hx
    have hND : P.Nodup := List.nodup_iff_injective_get.mpr
      (fun i j hij=>hS.injective (congrArg x hij))
    exact mem_iUnion₂.mpr ⟨P,mem_filter.mpr ⟨hW,hND⟩,hS⟩
  calc
    _ ≤ JSP960.PriorityClockLaw.clockMeasure μ (⋃ P∈W,{x : I→ℝ | StrictMono (x ∘ P.get)}) := measure_mono hIncl
    _ ≤ ∑ P∈W,JSP960.PriorityClockLaw.clockMeasure μ {x : I→ℝ | StrictMono (x ∘ P.get)} := measure_biUnion_finset_le _ _
    _ = (W.card:ℝ≥0∞)*((d+1).factorial:ℝ≥0∞)⁻¹ := by
      have hP (P : List I) (hP : P∈W) : JSP960.PriorityClockLaw.clockMeasure μ {x : I→ℝ | StrictMono (x ∘ P.get)} =
          ((d+1).factorial:ℝ≥0∞)⁻¹ := by
        obtain ⟨hM,hND⟩ := mem_filter.mp hP
        rw [degree_gate_strict_walk_probability μ P hND, degree_gate_walk_length adj R P d hM]
      rw [sum_congr rfl hP]
      simp
    _ ≤ _ := mul_le_mul_left (by
      exact_mod_cast (card_filter_le (degreeGateEndingWalks adj R d) List.Nodup).trans
        (degree_gate_endingwalk_bound adj R B hAdj d)) _
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
