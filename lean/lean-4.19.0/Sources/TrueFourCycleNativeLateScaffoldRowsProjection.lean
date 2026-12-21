module

public import TrueFourCycleNativeLateActualMatchedChart
public import TrueFourCycleNativeLateFixedOldOrderedBank
@[expose] public section

/-! Both the original geometry price and the trimmed old assay
ban use the very same fixed decoded scaffold. An equal row set
is enough to transfer the full preplant; no witness is chosen
from the unexplored suffix. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
noncomputable section

theorem decoded_clean_chart_scaffold_from_exact_old_rows
    (L : BirthLog m) (M : Finset Edge) (F : LabelledPlane PhysicalShapeNode)
    (hRows : F.visibleBirthList.toFinset=retainedPhysicalBirthRows L M) :
    F.decodedScaffold L.seed ∅=preplantRetainedPairs L (L.retainedBirths M) := by
  classical
  rw [LabelledPlane.decodedScaffold,Finset.union_empty,hRows,preplantRetainedPairs]
  congr 1
  ext e
  constructor
  · intro he
    obtain ⟨r,hr,he'⟩ := Finset.mem_biUnion.mp he
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hr
    change e∈decodedOldBirthRowSpokes (L.label i,L.pivot i) at he'
    rw [decoded_old_birth_row_spokes_matches] at he'
    rcases Finset.mem_insert.mp he' with rfl|he'
    · exact Finset.mem_image.mpr ⟨(i,false),Finset.mem_product.mpr ⟨hi,Finset.mem_univ _⟩,rfl⟩
    · obtain rfl := Finset.mem_singleton.mp he'
      exact Finset.mem_image.mpr ⟨(i,true),Finset.mem_product.mpr ⟨hi,Finset.mem_univ _⟩,rfl⟩
  · intro he
    obtain ⟨⟨i,b⟩,hi,rfl⟩ := Finset.mem_image.mp he
    have hi' := (Finset.mem_product.mp hi).1
    refine Finset.mem_biUnion.mpr ⟨(L.label i,L.pivot i),Finset.mem_image.mpr ⟨i,hi',rfl⟩,?_⟩
    change L.bornEdge i b∈decodedOldBirthRowSpokes (L.label i,L.pivot i)
    rw [decoded_old_birth_row_spokes_matches]
    cases b <;> simp

end
end JSP960.TrueFourCycle
