module

public import BookPrivateCavitySameMStaticRowForest
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open Reservoir
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem retained_walk_frozen_of_sub (A : V→V→Bool) (sym : ∀ a b,A a b=A b a)
    (mask : Sym2 V→Bool) (N : V→Finset V) (hN : ∀ x y,y∈N x→A x y=true) {k : ℕ} {x : V} {w : List V}
    (h : IsHostWalkFrom N k x w)
    (hMask : ∀ e∈walkFreezeEdges w,mask e=false) :
    IsHostWalkFrom (frozenNeighborhood (fullExposedEdges A sym mask)) k x w := by
  induction h with
  | zero x => exact .zero x
  | @next k x y w hxy hw ih =>
    have he : ∃ t,w=y::t := by cases hw <;> exact ⟨_,rfl⟩
    obtain ⟨t,rfl⟩ := he
    have hEdge : Sym2.mk (x,y)∈fullExposedEdges A sym mask := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,hN x y hxy,?_⟩
      exact hMask _ (by simp [walkFreezeEdges])
    exact .next (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hEdge⟩)
      (ih (fun e he=>hMask e (Finset.mem_insert_of_mem he)))

theorem retained_forest_exposed_of_sub (A : V→V→Bool) (sym : ∀ a b,A a b=A b a)
    (mask : Sym2 V→Bool) (N : V→Finset V) (hN : ∀ x y,y∈N x→A x y=true) (ks : List ℕ) (S : Finset V) (ps : List (List V))
    (h : ps∈forestAttachmentRoster N ks S)
    (hMask : ∀ e∈forestFreezeEdges ps,mask e=false) :
    ps∈forestAttachmentRoster (frozenNeighborhood (fullExposedEdges A sym mask)) ks S := by
  induction ks generalizing S ps with
  | nil => exact h
  | cons k ks ih =>
    obtain ⟨p,hP,hIm⟩ := Finset.mem_biUnion.mp h
    obtain ⟨q,hQ,rfl⟩ := Finset.mem_image.mp hIm
    obtain ⟨hPW,hRest⟩ := (outwardAttachmentRoster_mem _ _ _ _).mp hP
    obtain ⟨a,ha,hw⟩ := Finset.mem_biUnion.mp hPW
    have hW := retained_walk_frozen_of_sub A sym mask N hN ((fixedStartHostWalk_spec _ _ _ _).mp hw)
      (fun e he=>hMask e (Finset.mem_union_left _ he))
    have hTail := ih _ _ hQ (fun e he=>hMask e (Finset.mem_union_right _ he))
    exact Finset.mem_biUnion.mpr ⟨p,(outwardAttachmentRoster_mem _ _ _ _).mpr ⟨Finset.mem_biUnion.mpr
      ⟨a,ha,(fixedStartHostWalk_spec _ _ _ _).mpr hW⟩,hRest⟩,Finset.mem_image.mpr ⟨q,hTail,rfl⟩⟩

end JSP960.BookPrivateCavity.SameM

