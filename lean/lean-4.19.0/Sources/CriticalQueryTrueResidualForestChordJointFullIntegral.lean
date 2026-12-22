module

public import CriticalQueryTrueResidualForestChordIntegrateSum
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The coordinate chart computes a genuine clean-joint probability
under the uniform physical hom-label law, not an arbitrary chart mass. -/
theorem forest_clean_joint_full_integral (H : Finset X) (G : SimpleGraph X)
    (t : ForestShape) (F : Finset (ForestPosition t×ForestPosition t))
    (L : List (ForestPosition t)) (hL : L.Nodup) (hU : L.toFinset=univ)
    (f : ForestPosition t→X) :
    forestChartIntegrate H L (fun g=>
      let a := (forest_labeling_positions_equiv t).symm g
      (if ∀ ij∈F,forestCleanChord G t a ij.1 ij.2 then 1 else 0)*
        forestHomFactorWeight H G t none a) f = forestCleanJointMass H G t F := by
  classical
  let A := forestLabelings H G t none
  let E := forest_labeling_positions_equiv (X:=X) t
  let : Fintype (ForestLabeling X t) := Fintype.ofEquiv _ E.symm
  let W := fun a=> (if ∀ ij∈F,forestCleanChord G t a ij.1 ij.2 then (1:ℝ) else 0)*
        forestHomFactorWeight H G t none a
  let U := univ.filter (fun a : ForestLabeling X t=>∀ i,forestPosLabel t a i∈H)
  have hPos (g : ForestPosition t→X) (i : ForestPosition t) :
      forestPosLabel t (E.symm g) i=g i := by
    rw [←forest_labeling_positions_apply]
    exact congrFun (E.apply_symm_apply g) i
  have hMem (g : ForestPosition t→X) :
      g∈forestChartCompletions H L f ↔ ∀ i,g i∈H := by
    rw [forest_chart_completions_mem]
    have hLi : ∀ i,i∈L := fun i=>List.mem_toFinset.mp (hU.symm ▸ mem_univ i)
    simp [hLi]
  change forestChartIntegrate H L (fun g=>W (E.symm g)) f=_
  rw [forest_chart_integrate_eq_sum H L hL]
  have hS : (∑ g∈forestChartCompletions H L f,W (E.symm g))=∑ a∈U,W a := by
    apply sum_bij (fun g _=>E.symm g)
    · intro g hg
      exact mem_filter.mpr ⟨mem_univ _,fun i=>hPos g i ▸ (hMem g).mp hg i⟩
    · intro g hg k hk h
      exact E.symm.injective h
    · intro a ha
      refine ⟨E a,(hMem _).mpr ?_,E.symm_apply_apply a⟩
      intro i
      rw [forest_labeling_positions_apply]
      exact (mem_filter.mp ha).2 i
    · intro g hg; rfl
  rw [hS]
  have hS2 : (∑ a∈A,W a)=∑ a∈U,W a := by
    apply sum_subset
    · intro a ha
      exact mem_filter.mpr ⟨mem_univ _,(forest_hom_labeling_position_iff H G t none a).mp ha |>.1⟩
    · intro a hU hNot
      unfold W
      rw [forest_hom_factor_exact,ite_eq_right hNot,mul_zero]
  rw [←hS2]
  have hW : (∑ a∈A,W a)=∑ a∈A.filter (fun a=>∀ ij∈F,forestCleanChord G t a ij.1 ij.2),
      1/(A.card:ℝ) := by
    rw [sum_filter]
    apply sum_congr rfl
    intro a ha
    unfold W
    rw [forest_hom_factor_exact,ite_eq_left ha]
    split <;> simp_all [A]
  rw [hW,sum_const,nsmul_eq_mul]
  unfold forestCleanJointMass
  ring
end
end JSP960.CriticalQuery.FixedSample
