module

public import CriticalQueryTrueResidualForestChordOneAlias
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {X : Type*}

def forestChordEdgesTest (G : SimpleGraph X) (t : ForestShape)
    (F : Finset (ForestPosition t×ForestPosition t)) (g : ForestPosition t→X) : ℝ :=
  ∏ e∈F,forestAdjMatrix G (g e.1) (g e.2)

def forestChordCleanTest (G : SimpleGraph X) (t : ForestShape)
    (F : Finset (ForestPosition t×ForestPosition t)) (g : ForestPosition t→X) : ℝ :=
  if ∀ ij∈F,forestCleanChord G t ((forest_labeling_positions_equiv t).symm g) ij.1 ij.2 then 1 else 0

def forestChordContamination (G : SimpleGraph X) (t : ForestShape)
    (F : Finset (ForestPosition t×ForestPosition t)) (g : ForestPosition t→X)
    (e : ForestPosition t×ForestPosition t) (z : ForestPosition t) (rev : Bool) : ℝ :=
  (if g (if rev then e.2 else e.1)=g z then (1:ℝ) else 0) *
    forestChordEdgesTest G t (F.erase e) g

theorem forest_chord_edge_test_nonneg (G : SimpleGraph X) (t : ForestShape)
    (F : Finset (ForestPosition t×ForestPosition t)) (g : ForestPosition t→X) :
    0≤forestChordEdgesTest G t F g := by
  apply prod_nonneg
  intro e he
  unfold forestAdjMatrix
  split <;> norm_num

theorem forest_chord_edge_test_ite (G : SimpleGraph X) (t : ForestShape)
    (F : Finset (ForestPosition t×ForestPosition t)) (g : ForestPosition t→X) :
    forestChordEdgesTest G t F g=(if ∀ e∈F,G.Adj (g e.1) (g e.2) then 1 else 0) := by
  classical
  by_cases h : ∀ e∈F,G.Adj (g e.1) (g e.2)
  · rw [ite_eq_left h]
    apply prod_eq_one
    intro e he
    simp [forestAdjMatrix,h e he]
  · rw [ite_eq_right h]
    push Not at h
    obtain ⟨e,he,hE⟩:=h
    unfold forestChordEdgesTest
    rw [←prod_erase_mul _ _ he]
    simp [forestAdjMatrix,hE]

/-- If all ordinary chord edges appear but cleanliness fails, at least
one replacement witness sets one endpoint equal to a template neighbor
of the other. Drop the chord at that witness; retain every other
positive-edge test. -/
theorem forest_chord_contamination_pointwise (G : SimpleGraph X) (t : ForestShape)
    (F : Finset (ForestPosition t×ForestPosition t)) (g : ForestPosition t→X) :
    forestChordEdgesTest G t F g-forestChordCleanTest G t F g ≤
      ∑ e∈F,((∑ z∈forestTemplateNeighbors t e.2,forestChordContamination G t F g e z false)+
        (∑ z∈forestTemplateNeighbors t e.1,forestChordContamination G t F g e z true)) := by
  classical
  let f := (forest_labeling_positions_equiv t).symm g
  have hEq (j : ForestPosition t) : forestPosLabel t f j=g j := by
    rw [←forest_labeling_positions_apply]
    exact congrFun ((forest_labeling_positions_equiv t).apply_symm_apply g) j
  have hNN (e : ForestPosition t×ForestPosition t) (z : ForestPosition t) (r : Bool) :
      0≤forestChordContamination G t F g e z r := by
    unfold forestChordContamination
    apply mul_nonneg _ (forest_chord_edge_test_nonneg G t _ g)
    split <;> split <;> norm_num
  rw [forest_chord_edge_test_ite]
  by_cases h : ∀ e∈F,G.Adj (g e.1) (g e.2)
  · rw [ite_eq_left h]
    unfold forestChordCleanTest
    by_cases hc : ∀ e∈F,forestCleanChord G t f e.1 e.2
    · rw [ite_eq_left hc,sub_self]
      exact sum_nonneg (fun e he=>add_nonneg (sum_nonneg (fun z hz=>hNN e z false))
        (sum_nonneg (fun z hz=>hNN e z true)))
    · rw [ite_eq_right hc,sub_zero]
      push Not at hc
      obtain ⟨e,he,hn⟩:=hc
      have hCont : (∃ z∈forestTemplateNeighbors t e.2,g e.1=g z) ∨
          (∃ z∈forestTemplateNeighbors t e.1,g e.2=g z) := by
        apply Classical.byContradiction
        intro hnone
        apply hn
        unfold forestCleanChord
        simp only [hEq]
        exact ⟨h e he,fun z hz he=>hnone (Or.inl ⟨z,mem_filter.mpr ⟨mem_univ _,hz⟩,he⟩),
          fun z hz he=>hnone (Or.inr ⟨z,mem_filter.mpr ⟨mem_univ _,hz⟩,he⟩)⟩
      have hErase : forestChordEdgesTest G t (F.erase e) g=1 := by
        rw [forest_chord_edge_test_ite,ite_eq_left (fun q hq=>h q (mem_erase.mp hq).2)]
      let bill := fun e => (∑ z∈forestTemplateNeighbors t e.2,forestChordContamination G t F g e z false)+
        (∑ z∈forestTemplateNeighbors t e.1,forestChordContamination G t F g e z true)
      have hTotal : bill e≤∑ ee∈F,bill ee := single_le_sum (f:=bill)
        (fun ee _=>add_nonneg (sum_nonneg (fun z _=>hNN ee z false))
          (sum_nonneg (fun z _=>hNN ee z true))) he
      rcases hCont with ⟨z,hz,heq⟩|⟨z,hz,heq⟩
      · have hZ := single_le_sum (fun z _=>hNN e z false) hz
        have hE : forestChordContamination G t F g e z false=1 := by
          simp [forestChordContamination,heq,hErase]
        rw [hE] at hZ
        exact (hZ.trans (le_add_of_nonneg_right (sum_nonneg (fun z _=>hNN e z true)))).trans hTotal
      · have hZ := single_le_sum (fun z _=>hNN e z true) hz
        have hE : forestChordContamination G t F g e z true=1 := by
          simp [forestChordContamination,heq,hErase]
        rw [hE] at hZ
        exact (hZ.trans (le_add_of_nonneg_left (sum_nonneg (fun z _=>hNN e z false)))).trans hTotal
  · rw [ite_eq_right h]
    have hc : 0≤forestChordCleanTest G t F g := by
      unfold forestChordCleanTest
      split <;> norm_num
    exact (sub_nonpos.mpr hc).trans (sum_nonneg (fun e he=>add_nonneg
      (sum_nonneg (fun z hz=>hNN e z false)) (sum_nonneg (fun z hz=>hNN e z true))))
end
end JSP960.CriticalQuery.FixedSample
