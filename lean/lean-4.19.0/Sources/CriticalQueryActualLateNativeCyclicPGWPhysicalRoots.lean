module

public import CriticalQueryActualLateNativeCyclicPGWPhysicalProfile
public import CriticalQueryActualLateNativeReferenceForestAtomPGWRingCount
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section

private theorem native_list_move_head {V : Type*} (x : V) (a b : List V) :
    (x::(a++b)).Perm (a++x::b) := by
  induction a with
  | nil => exact List.Perm.refl _
  | cons c a hi => exact (List.Perm.swap c x _).trans (List.Perm.cons c hi)

/-- Choose a new order of original objects to realize any permutation of
their color word. Colors need not be injective. -/
theorem native_list_reorder_from_colour {V I : Type*} (f : V→I) (xs : List V) (ys : List I)
    (h : (xs.map f).Perm ys) : ∃ z : List V,z.Perm xs ∧ z.map f=ys := by
  induction ys generalizing xs with
  | nil =>
    have hL := h.length_eq
    simp only [List.length_map,List.length_nil,List.length_eq_zero_iff] at hL
    subst xs
    exact ⟨[],List.Perm.nil,rfl⟩
  | cons y ys ih =>
    have hM : y∈xs.map f := h.mem_iff.mpr List.mem_cons_self
    obtain ⟨x,hx,hxy⟩ := List.mem_map.mp hM
    obtain ⟨a,b,rfl⟩ := List.append_of_mem hx
    have hp : (x::(a++b)).Perm (a++x::b) := native_list_move_head x a b
    have hT : ((a++b).map f).Perm ys := by
      have hi := (hp.map f).trans h
      rw [List.map_cons,hxy] at hi
      exact hi.cons_inv
    obtain ⟨u,hu,he⟩ := ih _ hT
    exact ⟨x::u,(List.Perm.cons x hu).trans hp,by simp [hxy,he]⟩

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
/-- On any physical catalogue support, pick a literal cyclic word with
the complete adjacency chart, not just the successive positive edges. -/
theorem native_physical_root_word (G : SimpleGraph V) (C : Finset V)
    (h : forestChordlessCycleSupport G C) :
    ∃ m, C.card=m+1 ∧ ∃ e : Fin (m+1)↪V, univ.image e=C ∧ ∀ i j : Fin (m+1),
      G.Adj (e i) (e j)↔(i.val,j.val)∈nativePGWRingBlock 0 (m+1) := by
  obtain ⟨m,hm,e,hAdj,hNo,hSet⟩ := h
  have hC : C.card=m+1 := by
    rw [←hSet,card_image_of_injective _ e.injective,card_univ,Fintype.card_fin]
  refine ⟨m,hC,e,hSet,?_⟩
  have hSuc (i : Fin (m+1)) : (i+1).val=(i.val+1)%(m+1) := by
    rw [Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt (by omega : 1<m+1)]
  intro i j
  have hRing : (i.val,j.val)∈nativePGWRingBlock 0 (m+1) ↔ j=i+1∨i=j+1 := by
    rw [native_pgw_ring_block_mem]
    simp only [Nat.zero_add]
    constructor
    · rintro ⟨k,_,hk|hk⟩
      · exact Or.inl (Fin.ext (by rw [hk.2,hSuc,hk.1]))
      · exact Or.inr (Fin.ext (by rw [hk.2,hSuc,hk.1]))
    · rintro (h|h)
      · exact ⟨i.val,i.isLt,Or.inl ⟨rfl,by rw [h,hSuc]⟩⟩
      · exact ⟨j.val,j.isLt,Or.inr ⟨rfl,by rw [h,hSuc]⟩⟩
  rw [hRing]
  constructor
  · intro h
    rcases hNo _ _ h with h|h
    · exact Or.inl h
    · right
      rw [h]
      simp
  · rintro (h|h)
    · rw [h]
      exact hAdj i
    · rw [h]
      exact G.symm.symm _ _ (hAdj j)

#print axioms native_list_reorder_from_colour
#print axioms native_physical_root_word
end
end JSP960.CriticalQuery.FixedSample
