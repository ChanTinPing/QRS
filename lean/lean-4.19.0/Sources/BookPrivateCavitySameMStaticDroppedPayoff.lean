module

public import BookPrivateCavitySameMStaticDroppedWitnesses
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open scoped BigOperators
variable {I V J : Type*} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] [DecidableEq J]

noncomputable def fullSamplePairWeight (A : V→V→Bool) (row : I→Bool→V→Bool)
    (i : I) (m : ℝ) (xy : V×V) : ℝ :=
  exteriorCodegree (edgeWeight (multiRootGraph A row))
    (Sum.inl (i,false)) (Sum.inl (i,true)) (Sum.inr xy.1) (Sum.inr xy.2)-m

noncomputable def reducedSamplePairWeight (A : V→V→Bool) (m : ℝ) (xy : V×V) : ℝ :=
  reducedCodegree A xy.1 xy.2-m

theorem root_drop_crossPayoff_error (A : V→V→Bool) (row : I→Bool→V→Bool)
    (i : I) (comp : V→J) (m : ℝ) :
    |rowCrossPayoff comp (fullSamplePairWeight A row i m) (row i)-
      rowCrossPayoff comp (reducedSamplePairWeight A m) (row i)| ≤
      ∑ xy∈(xorRowsSupport (row i))×ˢ(xorRowsSupport (row i)),
        droppedRootWitnesses row i xy.1 xy.2 := by
  let F := crossTerms comp
  let R := xorRowsSupport (row i)
  let D (xy : V×V) := droppedRootWitnesses row i xy.1 xy.2
  let d (xy : V×V) := D xy*rowSign (row i) xy.1*rowSign (row i) xy.2
  have hE : (rowCrossPayoff comp (fullSamplePairWeight A row i m) (row i)-
      rowCrossPayoff comp (reducedSamplePairWeight A m) (row i))=∑ xy∈F,d xy := by
    unfold rowCrossPayoff
    rw [←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro xy _
    unfold fullSamplePairWeight reducedSamplePairWeight
    rw [emptyRootBlock_exteriorCodegree_split]
    unfold d D
    ring
  have hZ (xy : V×V) (hn : xy∉R×ˢR) : d xy=0 := by
    unfold R xorRowsSupport at hn
    simp only [Finset.mem_product,Finset.mem_filter,Finset.mem_univ,true_and] at hn
    by_cases hx : row i false xy.1=row i true xy.1
    · simp [d,rowSign,hx]
    · have hy : row i false xy.2=row i true xy.2 := by
        by_contra h
        exact hn ⟨hx,h⟩
      simp [d,rowSign,hy]
  have hSub : (∑ xy∈F,d xy)=∑ xy∈F∩(R×ˢR),d xy := by
    symm
    apply Finset.sum_subset Finset.inter_subset_left
    intro xy hf hh
    exact hZ xy (fun hr=>hh (Finset.mem_inter.mpr ⟨hf,hr⟩))
  rw [hE,hSub]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply (Finset.sum_le_sum (fun xy hx=>?_)).trans
  · exact (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
      (fun xy _ _=>droppedRootWitnesses_nonneg row i xy.1 xy.2))
  · have hxy := Finset.mem_product.mp (Finset.mem_inter.mp hx).2
    have h1 := (Finset.mem_filter.mp hxy.1).2
    have h2 := (Finset.mem_filter.mp hxy.2).2
    unfold d
    rw [abs_mul,abs_mul,rowSign_abs,rowSign_abs]
    simp [h1,h2,D,abs_of_nonneg (droppedRootWitnesses_nonneg row i xy.1 xy.2)]

end JSP960.BookPrivateCavity.SameM
