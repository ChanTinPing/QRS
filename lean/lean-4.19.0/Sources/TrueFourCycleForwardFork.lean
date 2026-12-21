module

public import TrueFourCycleTrueForwardForest
public import Mathlib.Data.Finset.Max
@[expose] public section

/-! The two genuine influence ancestries form at most three monotone
pieces. A physical occurrence common to both ancestries cannot be
paid separately on each route: their entire past up to it is common. -/
namespace JSP960.TrueFourCycle
noncomputable section

theorem ordered_ancestries_fork {I : Type*} [LinearOrder I]
    (paths : I → List I)
    (hOwn : ∀i,i∈paths i)
    (hOrd : ∀i,(paths i).Pairwise (· < ·))
    (hParent : ∀ {i j},j∈paths i → List.IsPrefix (paths j) (paths i))
    (i j : I) :
    ∃ stem l r, paths i=stem++l ∧ paths j=stem++r ∧
      stem.Disjoint l ∧ stem.Disjoint r ∧ l.Disjoint r := by
  let C := (paths i).toFinset ∩ (paths j).toFinset
  by_cases hC : C.Nonempty
  · let k := C.max' hC
    have hK : k∈C := Finset.max'_mem C hC
    have hi : k∈paths i := List.mem_toFinset.mp (Finset.mem_inter.mp hK).1
    have hj : k∈paths j := List.mem_toFinset.mp (Finset.mem_inter.mp hK).2
    obtain ⟨l,hl⟩ := hParent hi
    obtain ⟨r,hr⟩ := hParent hj
    have hL := List.pairwise_append.mp (hl.symm ▸ hOrd i :
      (paths k++l).Pairwise (· < ·))
    have hR := List.pairwise_append.mp (hr.symm ▸ hOrd j :
      (paths k++r).Pairwise (· < ·))
    refine ⟨paths k,l,r,hl.symm,hr.symm,?_,?_,?_⟩
    · exact List.disjoint_left.mpr (fun z hl₁ hl₂ => lt_irrefl z (hL.2.2 z hl₁ z hl₂))
    · exact List.disjoint_left.mpr (fun z hr₁ hr₂ => lt_irrefl z (hR.2.2 z hr₁ z hr₂))
    · apply List.disjoint_left.mpr
      intro z hzL hzR
      have hz : z∈C := Finset.mem_inter.mpr
        ⟨List.mem_toFinset.mpr (hl ▸ List.mem_append_right _ hzL),
          List.mem_toFinset.mpr (hr ▸ List.mem_append_right _ hzR)⟩
      have hu : z≤k := Finset.le_max' C z hz
      exact (not_lt_of_ge hu) (hL.2.2 k (hOwn k) z hzL)
  · refine ⟨[],paths i,paths j,rfl,rfl,by simp,by simp,?_⟩
    apply List.disjoint_left.mpr
    intro z hzL hzR
    exact hC ⟨z,Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hzL,List.mem_toFinset.mpr hzR⟩⟩

theorem actual_active_ancestry_contains_self {E : Type*} [DecidableEq E]
    (H : Finset E) (L : List (SharedDeleteMark E))
    (i : Fin (actualActiveDeleteTrace (H,H) L).length) : i∈actualActiveAncestry H L i := by
  rw [actualActiveAncestry]
  split <;> simp

theorem actual_active_ancestry_exact_fork {E : Type*} [DecidableEq E]
    (H : Finset E) (L : List (SharedDeleteMark E))
    (i j : Fin (actualActiveDeleteTrace (H,H) L).length) :
    ∃ stem l r, actualActiveAncestry H L i=stem++l ∧
      actualActiveAncestry H L j=stem++r ∧ stem.Disjoint l ∧ stem.Disjoint r ∧ l.Disjoint r :=
  ordered_ancestries_fork (actualActiveAncestry H L) (actual_active_ancestry_contains_self H L)
    (fun k => (actualActiveAncestry_strict H L k).1)
    (fun {i j} h => actualActiveAncestry_prefix_at_shared_mark H L i j h) i j

end
end JSP960.TrueFourCycle

