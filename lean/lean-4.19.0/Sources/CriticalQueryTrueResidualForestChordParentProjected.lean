module

public import CriticalQueryTrueResidualForestChordRelativeIntegral
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Upper-bound every original clean witness by its genuine physical
parent-only relaxation on a compressed chart of at most 8m vertices. -/
theorem forest_clean_joint_mass_le_projected (H : Finset X) (G : SimpleGraph X)
    (t : ForestShape) (F : Finset (ForestPosition t×ForestPosition t))
    (hne : H.Nonempty) (hH : ∀ x∈H,(forestAllowed H G (some x)).Nonempty) :
    ∃ (C : ForestMarkedChart (ForestPosition t) X) (T : Finset (ForestPosition t))
      (w : ForestPosition t→List (ForestPosition t)),
      forestChordParentSet t F⊆T ∧ T.card≤8*F.card ∧ C.Valid H T (forestPosDepth t) ∧
      (forestPhysicalMarkedChart H G t).Traces C H T w ∧
      ∀ f : ForestPosition t→X, (∀ i,f i∈H) →
        forestCleanJointMass H G t F ≤ forestChartIntegrate H T.toList
          (forestChartWeighted C T none (forestParentCleanJointTest G t F)) f := by
  classical
  let M := forestChordParentSet t F
  let Q := forestParentCleanJointTest G t F
  let E := forest_labeling_positions_equiv (X:=X) t
  let W := fun g=>forestHomFactorWeight H G t none (E.symm g)
  let Q₀ := fun g=>if ∀ ij∈F,forestCleanChord G t (E.symm g) ij.1 ij.2 then (1:ℝ) else 0
  obtain ⟨C,T,J,w,hM,hCard,hC,hTrace,hJn,hJ,hProj⟩ :=
    forest_actual_small_mark_projection_traces H G t hne hH M
  refine ⟨C,T,w,hM,?_,hC,hTrace,?_⟩
  · have h := forest_chord_parent_set_card t F
    change M.card≤4*F.card at h
    omega
  intro f hf
  let L := J++T.toList
  have hL : L.Nodup := List.nodup_append.mpr
    ⟨hJn,T.nodup_toList,fun v hv w hvt hvw=>by
      subst w
      have hInJ : v∈J.toFinset := List.mem_toFinset.mpr hv
      have hInT : v∈T := by simpa using! hvt
      rw [hJ] at hInJ
      exact (mem_sdiff.mp hInJ).2 hInT⟩
  have hLU : L.toFinset=univ := by
    simp only [L,List.toFinset_append,hJ,toList_toFinset]
    ext v
    simp
  have hClean := forest_clean_joint_full_integral H G t F L hL hLU f
  change forestChartIntegrate H L (fun g=>Q₀ g*W g) f=forestCleanJointMass H G t F at hClean
  rw [←hClean]
  have hLe : forestChartIntegrate H L (fun g=>Q₀ g*W g) f ≤
      forestChartIntegrate H L (fun g=>Q g*W g) f := by
    rw [forest_chart_integrate_eq_sum H L hL,forest_chart_integrate_eq_sum H L hL]
    apply sum_le_sum
    intro g _
    have hW : 0≤W g := by
      unfold W
      rw [forest_hom_factor_exact]
      split <;> positivity
    apply mul_le_mul_of_nonneg_right _ hW
    unfold Q₀ Q forestParentCleanJointTest
    by_cases h : ∀ ij∈F,forestCleanChord G t (E.symm g) ij.1 ij.2
    · have hP : ∀ ij∈F,forestPhysicalParentClean G t g ij.1 ij.2 :=
        fun ij hij=>forest_clean_implies_parent_clean G t g _ _ (h ij hij)
      rw [ite_eq_left h,ite_eq_left hP]
    · simp only [ite_eq_right h]
      split <;> norm_num
  refine hLe.trans_eq ?_
  rw [show L=J++T.toList from rfl,forest_chart_integrate_append]
  apply forest_chart_integrate_congr H T.toList _ _ _ f hf
  intro g hg
  exact hProj Q (fun v hv g z=>forest_parent_clean_support G t F _ _ (by
    intro i hi
    have hn : i≠v := fun he=>hv (he ▸ hi)
    exact Function.update_of_ne hn _ _)) g hg
end
end JSP960.CriticalQuery.FixedSample
