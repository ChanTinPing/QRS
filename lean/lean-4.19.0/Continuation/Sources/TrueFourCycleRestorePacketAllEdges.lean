module

public import TrueFourCycleRestoreActualCellChoose
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity JSP960.BookSingleSurvival.PrefixMixture
open scoped Classical
noncomputable section

/-- The actual finite packet has as many disjoint root labels as
    physical edges in the induced seed. Surjectivity is therefore
    forced; it does not depend on a particular roster enumeration. -/
theorem restore_actual_packet_full_coverage {n : ℕ} (a b c d : Fin n) (F : Finset Edge)
    (w : PrefixTrace (lowerCommonSteps n)) (R : RestoreActualPacket a b c d F w) :
    let g := host (physicalCompleteGraph n) w
    ∀ e : HostEdge g,e.val∈restoreRimSeed g a b c d ↔ ∃ i,R.edges i=e := by
  intro g e
  let f (i : Fin F.card) : ↥F := ⟨(R.edges i).val,R.seed_exact ▸ R.edge_inside i⟩
  have hI : Function.Injective f := fun i j h=>R.edges.injective (Subtype.ext (congrArg (fun e : ↥F => e.val) h))
  have hBij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hI,by simp⟩
  constructor
  · intro he
    obtain ⟨i,hi⟩ := hBij.surjective ⟨e.val,R.seed_exact ▸ he⟩
    exact ⟨i,Subtype.ext (congrArg (fun e : ↥F => e.val) hi)⟩
  · rintro ⟨i,rfl⟩
    exact R.edge_inside i

end
end JSP960.TrueFourCycle
