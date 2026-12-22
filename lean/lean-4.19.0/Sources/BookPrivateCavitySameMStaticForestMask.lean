module

public import BookPrivateCavitySameMStaticSusceptibilityForest
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open Reservoir
variable {V : Type*} [DecidableEq V]

def walkFreezeEdges : List V→Finset (Sym2 V)
  | []=>∅
  | [_]=>∅
  | x::y::l=>insert (Sym2.mk.uncurry (x,y)) (walkFreezeEdges (y::l))

def forestFreezeEdges : List (List V)→Finset (Sym2 V)
  | []=>∅
  | p::ps=>walkFreezeEdges p∪forestFreezeEdges ps

theorem walkFreezeEdges_card_le (N : V→Finset V)
    {k : ℕ} {x : V} {w : List V} (h : IsHostWalkFrom N k x w) :
    (walkFreezeEdges w).card≤k := by
  induction h with
  | zero x => simp [walkFreezeEdges]
  | @next k x y w hxy hw ih =>
    have he : ∃ t,w=y::t := by cases hw <;> exact ⟨_,rfl⟩
    obtain ⟨t,rfl⟩ := he
    rw [walkFreezeEdges]
    exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ih 1)

theorem forestFreezeEdges_card_le (N : V→Finset V) (ks : List ℕ) (S : Finset V) (ps : List (List V))
    (h : ps∈forestAttachmentRoster N ks S) : (forestFreezeEdges ps).card≤ks.sum := by
  induction ks generalizing S ps with
  | nil =>
    have hs : ps=[] := Finset.mem_singleton.mp h
    simp [hs,forestFreezeEdges]
  | cons k ks ih =>
    obtain ⟨p,hP,hIm⟩ := Finset.mem_biUnion.mp h
    obtain ⟨q,hQ,rfl⟩ := Finset.mem_image.mp hIm
    obtain ⟨x,_,hW⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hP).1
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add
      (walkFreezeEdges_card_le N ((fixedStartHostWalk_spec _ _ _ _).mp hW)) (ih _ _ hQ))

theorem outwardAttachmentRoster_mem (N : V→Finset V) (S : Finset V) (k : ℕ) (p : List V) :
    p∈outwardAttachmentRoster N S k ↔
      (p∈S.biUnion (fixedStartHostWalk N k)) ∧ (p.Nodup ∧ ∀ x∈p.tail,x∉S) := by
  exact Finset.mem_filter

variable [Fintype V]

theorem retained_walk_frozen (A : V→V→Bool) (sym : ∀ a b,A a b=A b a)
    (mask : Sym2 V→Bool) (u v : V) {k : ℕ} {x : V} {w : List V}
    (h : IsHostWalkFrom (xorNeighborhood A u v) k x w)
    (hMask : ∀ e∈walkFreezeEdges w,mask e=false) :
    IsHostWalkFrom (frozenNeighborhood (fullExposedEdges A sym mask)) k x w := by
  induction h with
  | zero x => exact .zero x
  | @next k x y w hxy hw ih =>
    have he : ∃ t,w=y::t := by cases hw <;> exact ⟨_,rfl⟩
    obtain ⟨t,rfl⟩ := he
    have hEdge : Sym2.mk.uncurry (x,y)∈fullExposedEdges A sym mask := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,(xor_neighborhood_mem A u v x y).mp hxy |>.2.2,?_⟩
      exact hMask _ (by simp [walkFreezeEdges])
    exact .next (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hEdge⟩)
      (ih (fun e he=>hMask e (Finset.mem_insert_of_mem he)))

theorem retained_forest_exposed (A : V→V→Bool) (sym : ∀ a b,A a b=A b a)
    (mask : Sym2 V→Bool) (u v : V) (ks : List ℕ) (S : Finset V) (ps : List (List V))
    (h : ps∈forestAttachmentRoster (xorNeighborhood A u v) ks S)
    (hMask : ∀ e∈forestFreezeEdges ps,mask e=false) :
    ps∈forestAttachmentRoster (frozenNeighborhood (fullExposedEdges A sym mask)) ks S := by
  induction ks generalizing S ps with
  | nil => exact h
  | cons k ks ih =>
    obtain ⟨p,hP,hIm⟩ := Finset.mem_biUnion.mp h
    obtain ⟨q,hQ,rfl⟩ := Finset.mem_image.mp hIm
    obtain ⟨hPW,hRest⟩ := (outwardAttachmentRoster_mem _ _ _ _).mp hP
    obtain ⟨a,ha,hw⟩ := Finset.mem_biUnion.mp hPW
    have hW := retained_walk_frozen A sym mask u v ((fixedStartHostWalk_spec _ _ _ _).mp hw)
      (fun e he=>hMask e (Finset.mem_union_left _ he))
    have hTail := ih _ _ hQ (fun e he=>hMask e (Finset.mem_union_right _ he))
    exact Finset.mem_biUnion.mpr ⟨p,(outwardAttachmentRoster_mem _ _ _ _).mpr ⟨Finset.mem_biUnion.mpr
      ⟨a,ha,(fixedStartHostWalk_spec _ _ _ _).mpr hW⟩,hRest⟩,Finset.mem_image.mpr ⟨q,hTail,rfl⟩⟩

end JSP960.BookPrivateCavity.SameM
