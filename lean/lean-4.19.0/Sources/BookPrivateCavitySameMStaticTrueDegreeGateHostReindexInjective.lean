module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostActualPaidPivot
public import BookPrivateCavitySameMStaticTrueDegreeGateHostForkInjectiveCode
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

theorem degree_gate_reindex_map_get
    {α β : Type*} (F : List α) (Z : List ℕ) (g : α → β) (d : α)
    (j i : ℕ) (hi : Z[j]? = some i) :
    ((Z.map fun i => (F[i]?).getD d).map g)[j]? = some (g ((F[i]?).getD d)) := by
  simp [List.getElem?_map,hi]

theorem degree_gate_reindex_map_injective
    {α β : Type*} (F F' : List α) (Z : List ℕ) (g : α → β) (d : α)
    (hLen : F.length = F'.length) (hZ : ∀ i < F.length, i ∈ Z)
    (h : (Z.map fun i => g ((F[i]?).getD d)) = Z.map fun i => g ((F'[i]?).getD d)) :
    F.map g = F'.map g := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < F.length
  · obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp (hZ i hi)
    have hs := congrArg (fun L : List β => L[j]?) h
    simp only [List.getElem?_map,hj,Option.map_some] at hs
    have hi' := hLen ▸ hi
    simpa [List.getElem?_map,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hi'] using hs
  · have hi' : F'.length ≤ i := hLen ▸ (le_of_not_gt hi)
    simp [List.getElem?_map,List.getElem?_eq_none (le_of_not_gt hi),List.getElem?_eq_none hi']

/-- The charged reordering loses neither the physical birth labels nor their slot roles. -/
theorem degree_gate_reindex_trace_preserves_labels_injection
    (F F' : List ((ℕ×ℕ)×ℕ)) (q : ℕ) (R : Finset ℕ)
    (hLen : F.length = F'.length) (hq : q < F.length) (hR : R ⊆ range F.length) :
    let Z := degreeGateRepeatSchedule F.length q R
    (degreeGateReindexTrace F Z).map Prod.snd =
      (degreeGateReindexTrace F' Z).map Prod.snd →
    F.map Prod.snd = F'.map Prod.snd := by
  intro Z h
  apply degree_gate_reindex_map_injective F F' Z Prod.snd ((0,0),0) hLen
  · intro i hi
    exact (degree_gate_repeat_schedule_mem _ _ _ hq hR _).mpr hi
  · simpa only [degreeGateReindexTrace,List.map_map,Function.comp_def] using h

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
