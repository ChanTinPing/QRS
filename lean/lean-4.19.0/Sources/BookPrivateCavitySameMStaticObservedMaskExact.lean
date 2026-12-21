module

public import BookPrivateCavitySameMStaticObservedFibre
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open Reservoir
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

def outsideGraphOfSet (E : Finset (Sym2 V)) (x y : V) : Bool := decide (Sym2.mk (x,y)∈E)

omit [Fintype V] in
theorem outsideGraphOfSet_symm (E : Finset (Sym2 V)) (x y : V) :
    outsideGraphOfSet E x y=outsideGraphOfSet E y x := by
  unfold outsideGraphOfSet
  exact congrArg (fun e=>decide (e∈E)) Sym2.eq_swap

omit [Fintype V] in
theorem outsideGraphOfSet_site (E : Finset (Sym2 V)) (e : Sym2 V) :
    fullHostSite (outsideGraphOfSet E) (outsideGraphOfSet_symm E) e=decide (e∈E) := by
  refine Sym2.inductionOn e ?_
  intro x y
  rfl

theorem actualFrozenOutside_eq_filter (E : Finset (Sym2 V)) (b : Sym2 V→Bool) :
    fullExposedEdges (outsideGraphOfSet E) (outsideGraphOfSet_symm E) b=
      E.filter (fun e=>b e=false) := by
  ext e
  simp [fullExposedEdges,outsideGraphOfSet_site]

theorem actual_mask_fibre_exact (E F : Finset (Sym2 V)) (b : Sym2 V→Bool)
    (hE : ∀ e∈E,¬e.IsDiag) (hF : ∀ e∈F,b e=false) :
    fullExposedEdges (outsideGraphOfSet E) (outsideGraphOfSet_symm E) b=F ↔
      F⊆E ∧ E⊆F∪fullMaskedEdges b := by
  rw [actualFrozenOutside_eq_filter]
  constructor
  · intro h
    refine ⟨h ▸ Finset.filter_subset _ _,?_⟩
    intro e he
    cases hb : b e
    · apply Finset.mem_union_left
      rw [←h]
      exact Finset.mem_filter.mpr ⟨he,hb⟩
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hE e he,hb⟩)
  · rintro ⟨hFe,hSub⟩
    ext e
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨he,hb⟩
      rcases Finset.mem_union.mp (hSub he) with h|h
      · exact h
      · have hh := (Finset.mem_filter.mp h).2.2
        simp [hb] at hh
    · intro h
      exact ⟨hFe h,hF e h⟩

theorem actual_exterior_budget_eq (E : Finset (Sym2 V)) (X : RowState V) (b : Sym2 V→Bool)
    (hE : ∀ e∈E,¬e.IsDiag) :
    exactOutsideFullBudget (outsideGraphOfSet E) (outsideGraphOfSet_symm E) b X=
      E.card+X.1.card+X.2.card := by
  have hAll : allFullHost (outsideGraphOfSet E) (outsideGraphOfSet_symm E)=E := by
    ext e
    simp only [allFullHost,allOffDiagonal,Finset.mem_filter,Finset.mem_univ,true_and,
      outsideGraphOfSet_site,decide_eq_true_eq]
    exact ⟨And.right,fun he=>⟨hE e he,he⟩⟩
  unfold exactOutsideFullBudget reservoirResidual maskCard
  rw [hAll,actualFrozenOutside_eq_filter]
  have hd : Disjoint (E.filter (fun e=>b e=false)) (E.filter (fun e=>b e=true)) := by
    rw [Finset.disjoint_left]
    intro e hf ht
    have hf' := (Finset.mem_filter.mp hf).2
    have ht' := (Finset.mem_filter.mp ht).2
    rw [hf'] at ht'
    contradiction
  have hu : E.filter (fun e=>b e=false)∪E.filter (fun e=>b e=true)=E := by
    ext e
    cases he : b e <;> simp [he]
  rw [←Finset.card_union_of_disjoint hd,hu]

end JSP960.BookPrivateCavity.SameM
