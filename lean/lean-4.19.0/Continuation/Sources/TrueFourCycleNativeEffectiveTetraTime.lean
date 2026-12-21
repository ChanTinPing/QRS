module

public import TrueFourCycleNativeTetraCanonicalCell
@[expose] public section

/-! The tetrahedron winner is a function of its one shared tape,
not of which of the three horizons is inspected. Variable-time
queries retain this exact common winner. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.IntegerCut JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open MeasureTheory Set Filter
open scoped BigOperators ENNReal Topology
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
local instance (P : Prop) : Decidable P := Classical.propDecidable P

private theorem native_tetra_winner_measurable (i : Fin 3) :
    MeasurableSet {z : TetraGreedyTape|winsGate tetraGreedyResources z.1 z.2 i} := by
  have hMark (j : Fin 3) : Measurable (fun z : TetraGreedyTape=>z.1 j) :=
    (measurable_pi_apply j).comp measurable_fst
  have hDeath (e : TetraPortKey) : Measurable (fun z : TetraGreedyTape=>z.2 e) :=
    (measurable_pi_apply e).comp measurable_snd
  have hLive (j : Fin 3) : MeasurableSet {z : TetraGreedyTape|liveGate tetraGreedyResources z.1 z.2 j} := by
    unfold liveGate
    have he : {z : TetraGreedyTape|∀ e∈tetraGreedyResources j,z.1 j<z.2 e} =
        ⋂ e : ↑(tetraGreedyResources j),{z : TetraGreedyTape|z.1 j<z.2 e.val} := by
      ext z; simp
    rw [he]
    exact MeasurableSet.iInter (fun e=>measurableSet_lt (hMark j) (hDeath e.val))
  have hEq : {z : TetraGreedyTape|winsGate tetraGreedyResources z.1 z.2 i} =
      {z : TetraGreedyTape|liveGate tetraGreedyResources z.1 z.2 i} ∩
      ⋂ j,({z : TetraGreedyTape|liveGate tetraGreedyResources z.1 z.2 j}ᶜ ∪
        {z : TetraGreedyTape|z.1 i≤z.1 j}) := by
    ext z; simp [winsGate,imp_iff_not_or]
  rw [hEq]
  exact (hLive i).inter (MeasurableSet.iInter
    (fun j=>(hLive j).compl.union (measurableSet_le (hMark i) (hMark j))))

theorem packed_tetra_variable_read_measurable {X : Type*} [MeasurableSpace X]
    (i : Fin 3) (t : X→ℝ) (ht : Measurable t) :
    Measurable (fun z : X×TetraGreedyTape=>packedTetraRead z.2.1 z.2.2 i (t z.1)) := by
  let S := {z : X×TetraGreedyTape|t z.1<z.2.2 (.inl i)∧
    ¬(winsGate tetraGreedyResources z.2.1 z.2.2 i∧z.2.1 i<t z.1)}
  have hTime : Measurable (fun z : X×TetraGreedyTape=>t z.1) := ht.comp measurable_fst
  have hMark : Measurable (fun z : X×TetraGreedyTape=>z.2.1 i) :=
    (measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)
  have hDeath : Measurable (fun z : X×TetraGreedyTape=>z.2.2 (.inl i)) :=
    (measurable_pi_apply _).comp (measurable_snd.comp measurable_snd)
  have hS : MeasurableSet S :=
    (measurableSet_lt hTime hDeath).inter
      (((native_tetra_winner_measurable i).preimage measurable_snd).inter
        (measurableSet_lt hMark hTime)).compl
  have hEq : (fun z : X×TetraGreedyTape=>packedTetraRead z.2.1 z.2.2 i (t z.1))=
      effectiveProbeEventWeight S := by
    funext z
    unfold packedTetraRead
    refine effective_bool_eq_event_weight S z _ ?_
    exact ⟨fun h => decide_eq_true h,fun h => of_decide_eq_true h⟩
  rw [hEq]
  exact effective_event_weight_measurable hS

theorem packed_tetra_moment_time_measurable
    (D : Measure TetraGreedyTape) [SFinite D] (j : Fin 3→Fin 3) :
    Measurable (tetraPackedActivePassive D j) := by
  let F (i : Fin 3) (z : (Fin 3→ℝ)×TetraGreedyTape) :=
    packedTetraRead z.2.1 z.2.2 (j i) (z.1 i)
  have hF (i : Fin 3) : Measurable (F i) :=
    packed_tetra_variable_read_measurable (j i) (fun t : Fin 3→ℝ=>t i) (measurable_pi_apply i)
  unfold tetraPackedActivePassive
  exact (((hF 0).mul ((hF 1).mul (hF 2))).stronglyMeasurable.integral_prod_right' (ν:=D)).measurable.sub
    (((hF 0).stronglyMeasurable.integral_prod_right' (ν:=D)).measurable.mul
      (((hF 1).mul (hF 2)).stronglyMeasurable.integral_prod_right' (ν:=D)).measurable)

theorem native_tetra_canonical_time_measurable (n : ℕ) (T : Offer) (z : ℕ)
    (roots : Fin 3→{e // e∈faceEdges T}) (hRoots : Function.Injective roots)
    (h : PrefixTrace (lowerCommonSteps n)) :
    Measurable (fun t=>nativeTetraCanonicalEffectiveCell n T z roots hRoots t h) := by
  classical
  unfold nativeTetraCanonicalEffectiveCell
  dsimp only
  split
  · split
    · letI : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
      exact packed_tetra_moment_time_measurable _ _
    · exact measurable_const
  · exact measurable_const

end
end JSP960.TrueFourCycle
