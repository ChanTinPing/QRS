module

public import CriticalQueryTrueResidualForestReferencePoincare
public import CriticalQueryTrueResidualForestUniformFaceLaw
@[expose] public section
namespace JSP960.CriticalQuery.Predictable
open Finset
open scoped Classical
noncomputable section
variable {E : Type*} [Fintype E] [DecidableEq E]

def forestLiftTopLabels {F : Finset E→Prop} {m : ℕ}
    (x : ForestLiftTop F m) : Finset (E⊕Fin m) :=
  x.val.1.val.disjSum x.val.2

omit [Fintype E] in
theorem forest_lift_top_labels_injective (F : Finset E→Prop) (m : ℕ) :
    Function.Injective (forestLiftTopLabels (F:=F) (m:=m)) := by
  intro x y he
  have hL := congrArg Finset.toLeft he
  have hR := congrArg Finset.toRight he
  simp only [forestLiftTopLabels,toLeft_disjSum,toRight_disjSum] at hL hR
  exact Subtype.ext (Prod.ext (Subtype.ext hL) hR)

omit [Fintype E] in
theorem forest_lift_top_labels_card (F : Finset E→Prop) (m : ℕ)
    (x : ForestLiftTop F m) : (forestLiftTopLabels x).card=m := by
  rw [forestLiftTopLabels,card_disjSum,x.property]

def forestLiftTopFlat (F : Finset E→Prop) (m : ℕ) (p : FiniteLaw (ForestLiftTop F m)) :
    FiniteLaw (Finset (E⊕Fin m)) :=
  mapLaw p forestLiftTopLabels

theorem forest_lift_top_flat_supported_rank (F : Finset E→Prop) (m : ℕ) (p : FiniteLaw (ForestLiftTop F m))
    (T : Finset (E⊕Fin m)) (h : 0<(forestLiftTopFlat F m p).mass T) : T.card=m := by
  by_cases he : ∃ x : ForestLiftTop F m,forestLiftTopLabels x=T
  · obtain ⟨x,rfl⟩:=he
    exact forest_lift_top_labels_card F m x
  · have hZ : (forestLiftTopFlat F m p).mass T=0 := by
      change (∑ x : ForestLiftTop F m,if forestLiftTopLabels x=T then p.mass x else 0)=0
      have hN (x : ForestLiftTop F m) : forestLiftTopLabels x≠T := fun h'=>he ⟨x,h'⟩
      simp [hN]
    exact False.elim (h.ne' hZ)

theorem forest_lift_top_flat_mass_exact (F : Finset E→Prop) (m : ℕ) (p : FiniteLaw (ForestLiftTop F m))
    (x : ForestLiftTop F m) :
    (forestLiftTopFlat F m p).mass (forestLiftTopLabels x)=p.mass x := by
  change (∑ y : ForestLiftTop F m,if forestLiftTopLabels y=forestLiftTopLabels x then p.mass y else 0)=_
  have he (y : ForestLiftTop F m) : forestLiftTopLabels y=forestLiftTopLabels x ↔ y=x :=
    (forest_lift_top_labels_injective F m).eq_iff
  simp [he]

theorem uniform_face_mass_at_top (q : FiniteLaw (Finset E)) (m : ℕ)
    (hr : ∀ T,0<q.mass T→T.card=m) (S : Finset E) (hS : S.card=m) :
    uniformFaceMass q S=q.mass S := by
  classical
  unfold uniformFaceMass
  rw [sum_eq_single S]
  · exact ite_eq_left Subset.rfl
  · intro T _ hT
    by_cases hST : S⊆T
    · have hZ : q.mass T=0 := by
        refine le_antisymm (le_of_not_gt (fun hP=>?_)) (q.nonneg T)
        have hCard : S.card=T.card := hS.trans (hr T hP).symm
        exact hT (eq_of_subset_of_card_le hST hCard.ge).symm
      rw [hZ,ite_eq_left hST]
    · exact ite_eq_right hST
  · simp
end
end JSP960.CriticalQuery.Predictable
