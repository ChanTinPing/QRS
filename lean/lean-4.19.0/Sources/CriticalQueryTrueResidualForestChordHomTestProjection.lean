module

public import CriticalQueryTrueResidualForestChordActualPairProducts
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {X : Type*} [Fintype X] [DecidableEq X]

theorem forest_hom_test_full_integral (H : Finset X) (G : SimpleGraph X)
    (t : ForestShape) (Q : (ForestPosition t→X)→ℝ)
    (L : List (ForestPosition t)) (hL : L.Nodup) (hU : L.toFinset=univ)
    (f : ForestPosition t→X) :
    forestChartIntegrate H L (fun g=>Q g*forestHomFactorWeight H G t none
      ((forest_labeling_positions_equiv t).symm g)) f =
      ∑ a∈forestLabelings H G t none,Q (forest_labeling_positions_equiv t a)/
        ((forestLabelings H G t none).card:ℝ) := by
  classical
  let A := forestLabelings H G t none
  let E := forest_labeling_positions_equiv (X:=X) t
  let : Fintype (ForestLabeling X t) := Fintype.ofEquiv _ E.symm
  let W := fun a=>Q (E a)*forestHomFactorWeight H G t none a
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
  have hQ : (fun g=>Q g*forestHomFactorWeight H G t none (E.symm g)) =
      (fun g=>W (E.symm g)) := by
    funext g
    unfold W
    rw [E.apply_symm_apply]
  change forestChartIntegrate H L (fun g=>Q g*forestHomFactorWeight H G t none (E.symm g)) f=_
  rw [hQ]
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
  apply sum_congr rfl
  intro a ha
  unfold W
  rw [forest_hom_factor_exact,ite_eq_left ha,div_eq_mul_one_div,one_mul]
  simp [E,div_eq_mul_inv]
/-- Exact physical uniform-hom expectation projected to an actual marked
Steiner chart, for any supported test. -/
theorem forest_hom_test_projection (H : Finset X) (G : SimpleGraph X)
    (t : ForestShape) (M : Finset (ForestPosition t))
    (hne : H.Nonempty) (hH : ∀ x∈H,(forestAllowed H G (some x)).Nonempty) :
    ∃ (C : ForestMarkedChart (ForestPosition t) X) (T : Finset (ForestPosition t))
      (w : ForestPosition t→List (ForestPosition t)),
      M⊆T ∧ T.card≤2*M.card ∧ C.Valid H T (forestPosDepth t) ∧
      (forestPhysicalMarkedChart H G t).Traces C H T w ∧
      ∀ (Q : (ForestPosition t→X)→ℝ),
        (∀ f g,(∀ v∈M,f v=g v) → Q f=Q g) →
      ∀ f : ForestPosition t→X, (∀ i,f i∈H) →
        forestChartIntegrate H T.toList (forestChartWeighted C T none Q) f =
          ∑ a∈forestLabelings H G t none,Q (forest_labeling_positions_equiv t a)/
            ((forestLabelings H G t none).card:ℝ) := by
  classical
  obtain ⟨C,T,J,w,hM,hCard,hC,hTrace,hJn,hJ,hProj⟩ :=
    forest_actual_small_mark_projection_traces H G t hne hH M
  refine ⟨C,T,w,hM,hCard,hC,hTrace,?_⟩
  intro Q hQ f hf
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
  rw [←forest_hom_test_full_integral H G t Q L hL hLU f,
      show L=J++T.toList from rfl,forest_chart_integrate_append]
  symm
  apply forest_chart_integrate_congr H T.toList _ _ _ f hf
  intro g hg
  exact hProj Q (fun v hv g z=>hQ _ _ (by
    intro i hi
    have hn : i≠v := fun he=>hv (he ▸ hi)
    exact Function.update_of_ne hn _ _)) g hg
end
end JSP960.CriticalQuery.FixedSample
