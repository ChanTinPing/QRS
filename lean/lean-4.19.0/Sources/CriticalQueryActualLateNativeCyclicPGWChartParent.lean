module

public import CriticalQueryActualLateNativeCyclicPGWGraphChart
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {r : ℕ} {G : SimpleGraph (Fin r)}

def NativePgwGraphChart.rank (F : NativePgwGraphChart G) (x : Fin r) := (F.σ.symm x).val

def NativePgwGraphChart.height (F : NativePgwGraphChart G) (x : Fin r) :=
  nativePgwOrdinalHeight F.ls.sum F.D F.hD F.hU (F.rank x)

def NativePgwGraphChart.parent (F : NativePgwGraphChart G) (x : Fin r) : Fin r :=
  let j := nativePgwParentRank F.ls.sum F.D F.hU (F.rank x)
  if hj : j<r then F.σ ⟨j,hj⟩ else x

theorem NativePgwGraphChart.visible_iff_seen (F : NativePgwGraphChart G) (x : Fin r) :
    (∃ y,G.Adj x y)↔F.rank x<F.D.known := by
  constructor
  · rintro ⟨y,hxy⟩
    exact (native_pgw_decorated_bounds F.ls F.D F.hD _ _ ((F.adj_rank x y).1 hxy)).1
  · intro hx
    by_cases h : F.rank x<F.ls.sum
    · obtain ⟨m,_,e,hE,hMem⟩ := (F.cyclic_iff_seed x).2 h
      obtain ⟨i,_,he⟩ := mem_image.mp hMem
      exact ⟨e (i+1),he ▸ hE i⟩
    · let p := nativePgwParentRank F.ls.sum F.D F.hU (F.rank x)
      have hQ : (p,F.rank x)∈F.D.parentPairs :=
        native_pgw_parent_rank_edge F.ls.sum F.D F.hU _ ⟨le_of_not_gt h,hx⟩
      have hp : p<r := ((F.hD.2.2 _ hQ).1.trans hx).trans_le F.hR
      refine ⟨F.σ ⟨p,hp⟩,(F.adj_rank _ _).2 ?_⟩
      rw [Equiv.symm_apply_apply]
      exact mem_union_right _ ((native_pgw_symmetrized_mem F.D.parentPairs _ _).2 (Or.inr hQ))

theorem NativePgwGraphChart.height_zero_iff (F : NativePgwGraphChart G) (x : Fin r) :
    F.height x=0↔nativePgwVertexOnCycle G x ∨ ¬∃ y,G.Adj x y := by
  unfold NativePgwGraphChart.height
  rw [native_pgw_ordinal_height_zero,F.cyclic_iff_seed,F.visible_iff_seen]
  change ¬(F.ls.sum≤F.rank x∧F.rank x<F.D.known)↔F.rank x<F.ls.sum∨¬F.rank x<F.D.known
  omega

theorem NativePgwGraphChart.parent_step (F : NativePgwGraphChart G) (x : Fin r)
    (h : 0<F.height x) : G.Adj x (F.parent x)∧F.height x=F.height (F.parent x)+1 := by
  let p := nativePgwParentRank F.ls.sum F.D F.hU (F.rank x)
  have hx : F.ls.sum≤F.rank x∧F.rank x<F.D.known := by
    by_contra hn
    exact h.ne' ((native_pgw_ordinal_height_zero _ _ _ _ _).2 hn)
  have hP := native_pgw_parent_rank_edge F.ls.sum F.D F.hU (F.rank x) hx
  change (p,F.rank x)∈F.D.parentPairs at hP
  have hp : p<r := ((F.hD.2.2 _ hP).1.trans hx.2).trans_le F.hR
  have he : F.parent x=F.σ ⟨p,hp⟩ := by unfold NativePgwGraphChart.parent; dsimp only; rw [dite_eq_left hp]
  have hr : F.rank (F.parent x)=p := by rw [he,NativePgwGraphChart.rank,Equiv.symm_apply_apply]
  constructor
  · apply (F.adj_rank _ _).2
    change (F.rank x,F.rank (F.parent x))∈_
    rw [hr]
    exact mem_union_right _ ((native_pgw_symmetrized_mem F.D.parentPairs _ _).2 (Or.inr hP))
  · unfold NativePgwGraphChart.height
    rw [hr]
    exact (native_pgw_ordinal_height_parent_step _ _ _ _ _ _ hP).2

theorem NativePgwGraphChart.height_edge (F : NativePgwGraphChart G) (x y : Fin r)
    (h : G.Adj x y) : F.height x≤F.height y+1 ∧
      (F.height y<F.height x→y=F.parent x) := by
  obtain ⟨h1,h2⟩ := native_pgw_ordinal_height_adjacent F.ls F.D F.hD F.hU (F.rank x) (F.rank y)
    ((F.adj_rank x y).mp h)
  refine ⟨h1,?_⟩
  intro hh
  have hp := h2 hh
  have hpr : nativePgwParentRank F.ls.sum F.D F.hU (F.rank x)<r := hp ▸ (F.σ.symm y).isLt
  unfold NativePgwGraphChart.parent
  dsimp only
  rw [dite_eq_left hpr]
  apply F.σ.symm.injective
  rw [Equiv.symm_apply_apply]
  exact Fin.ext hp

theorem NativePgwGraphChart.intrinsic_parent (F H : NativePgwGraphChart G) :
    F.height=H.height ∧ ∀ x,0<F.height x→F.parent x=H.parent x := by
  apply native_pgw_intrinsic_height_and_parent G F.height H.height F.parent H.parent
  · intro x
    rw [F.height_zero_iff,H.height_zero_iff]
  · exact F.parent_step
  · exact H.parent_step
  · exact fun x y h=>(F.height_edge x y h).1
  · exact fun x y h=>(H.height_edge x y h).1
  · exact fun x y h=>(F.height_edge x y h).2

#print axioms NativePgwGraphChart.intrinsic_parent
end
end JSP960.CriticalQuery.FixedSample

