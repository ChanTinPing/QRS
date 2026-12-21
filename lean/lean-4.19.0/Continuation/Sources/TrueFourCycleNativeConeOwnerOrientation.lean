module

public import TrueFourCycleNativeConeDirectedGate
public import TrueFourCycleConeOnlyFaces
public import TrueFourCycleIndexedPathUniqueness
@[expose] public section

/-! The physical owner support is enough to identify a cone frame once
its first active root is specified. Reversals are not counted twice. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookJointSurvival
noncomputable section

theorem named_face_sub_cone_core {L : ℕ} (v : ℕ) (xs : Fin (L+1)↪ℕ)
    (hv : ∀ i,v≠xs i) (U : Offer) (j : Fin L) (hU : faceVerts U={v,xs j.castSucc,xs j.succ}) :
    faceEdges U⊆conePathCore v xs := by
  rw [coneFace_exact_edges v xs hv U j hU]
  intro e he
  simp only [Finset.mem_insert,Finset.mem_singleton] at he
  rcases he with rfl|rfl|rfl
  · exact Finset.mem_insert_of_mem (Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨j.castSucc,Finset.mem_univ _,rfl⟩))
  · exact Finset.mem_insert_of_mem (Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨j.succ,Finset.mem_univ _,rfl⟩))
  · exact Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩))

private theorem cone_rim_adjacency_exact {L : ℕ} (xs : Fin (L+1)↪ℕ) (i j : Fin (L+1)) :
    edge (xs i) (xs j)∈conePathRims xs ↔ i.val+1=j.val∨j.val+1=i.val := by
  constructor
  · intro h
    obtain ⟨k,_,hk⟩ := Finset.mem_image.mp h
    rcases edge_eq_iff.mp hk with hp|hp
    · have ha := congrArg Fin.val (xs.injective hp.1)
      have hb := congrArg Fin.val (xs.injective hp.2)
      change k.val=i.val at ha
      change k.val+1=j.val at hb
      exact .inl (by omega)
    · have ha := congrArg Fin.val (xs.injective hp.1)
      have hb := congrArg Fin.val (xs.injective hp.2)
      change k.val=j.val at ha
      change k.val+1=i.val at hb
      exact .inr (by omega)
  · rintro (h|h)
    · let k : Fin L := ⟨i.val,by have hj := j.isLt; omega⟩
      exact Finset.mem_image.mpr ⟨k,Finset.mem_univ _,by
        rw [show k.castSucc=i from Fin.ext rfl,show k.succ=j from Fin.ext h]⟩
    · let k : Fin L := ⟨j.val,by have hi := i.isLt; omega⟩
      exact Finset.mem_image.mpr ⟨k,Finset.mem_univ _,by
        rw [show k.castSucc=j from Fin.ext rfl,show k.succ=i from Fin.ext h,edge_comm]⟩

set_option maxHeartbeats 13000000 in
theorem clean_open_owner_orientation_unique
    {L M : ℕ} (v w : ℕ) (xs : Fin (L+1)↪ℕ) (ys : Fin (M+1)↪ℕ)
    (hL : 3≤L) (hM : 3≤M) (hv : ∀ i,v≠xs i) (hw : ∀ i,w≠ys i)
    (hS : conePathVertices v xs=conePathVertices w ys)
    (hCore : conePathCore v xs=conePathCore w ys)
    (hSeed : conePathSeed v xs=conePathSeed w ys)
    (hFirst : coneSpoke v xs 0=coneSpoke w ys 0)
    (τ : Fin L→Offer) (ht : ∀ j,faceVerts (τ j)={v,xs j.castSucc,xs j.succ}) :
    v=w ∧ L=M ∧ HEq xs ys := by
  classical
  have hLen := congrArg Finset.card hS
  rw [conePathVertices_card v xs hv,conePathVertices_card w ys hw] at hLen
  have hLM : L=M := by omega
  subst M
  let k : Fin L := ⟨L-1,by omega⟩
  let firstGate : Fin L := ⟨0, by omega⟩
  have hAt (j : Fin L) : w=v∨w=xs j.castSucc∨w=xs j.succ := by
    have hC : faceEdges (τ j)⊆conePathCore w ys :=
      hCore ▸ named_face_sub_cone_core v xs hv (τ j) j (ht j)
    have hA := every_preplanted_long_path_face_meets_anchor w ys hw hL (τ j) hC
    simpa only [ht j,Finset.mem_insert,Finset.mem_singleton] using hA
  have hn (a : Fin (L+1)) (b : Fin (L+1)) (h : a.val<b.val) : xs a≠xs b :=
    fun e=>Nat.ne_of_lt h (congrArg Fin.val (xs.injective e))
  have ha : w=v :=
    equal_anchor_of_two_disjoint_gate_pairs v
      (xs firstGate.castSucc) (xs firstGate.succ) (xs k.castSucc) (xs k.succ) w
      (hn _ _ (by dsimp [k,firstGate]; omega)) (hn _ _ (by dsimp [k,firstGate]; omega))
      (hn _ _ (by dsimp [k,firstGate]; omega)) (hn _ _ (by dsimp [k,firstGate]; omega)) (hAt firstGate) (hAt k)
  subst w
  have h0 : xs 0=ys 0 := by
    rcases edge_eq_iff.mp hFirst with h|h
    · exact h.2
    · exact (hw 0 h.1).elim
  have hEach (i : Fin (L+1)) : ∃ j,ys i=xs j := by
    have hy : ys i∈conePathVertices v ys :=
      Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
    rcases Finset.mem_insert.mp (hS.symm ▸ hy) with hz|hz
    · exact (hw i hz.symm).elim
    · obtain ⟨j,_,h⟩ := Finset.mem_image.mp hz
      exact ⟨j,h.symm⟩
  have hSp : conePathSpokes v ys⊆conePathSpokes v xs := by
    intro e he
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨j,hj⟩ := hEach i
    exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,congrArg (edge v) hj.symm⟩
  have hSpEq : conePathSpokes v ys=conePathSpokes v xs :=
    Finset.eq_of_subset_of_card_le hSp (by rw [conePathSpokes_card,conePathSpokes_card])
  have hCeq : conePathClosure ys=conePathClosure xs := by
    have he : conePathClosure ys∈conePathSeed v xs :=
      hSeed.symm ▸ Finset.mem_insert_self _ _
    simp only [conePathSeed,Finset.mem_insert,Finset.mem_singleton] at he
    rcases he with h|h|h
    · exact h
    · exact (conePathClosure_not_spoke v ys hw) (by
        rw [h,hSpEq]; exact Finset.mem_image.mpr ⟨0,Finset.mem_univ _,rfl⟩) |>.elim
    · exact (conePathClosure_not_spoke v ys hw) (by
        rw [h,hSpEq]; exact Finset.mem_image.mpr ⟨Fin.last L,Finset.mem_univ _,rfl⟩) |>.elim
  have hR : conePathRims ys⊆conePathRims xs := by
    intro e he
    have hnC : e≠conePathClosure xs := fun h=>(conePathClosure_not_rim ys (by omega)) (hCeq.symm ▸ h ▸ he)
    have hnS : e∉conePathSpokes v xs := fun h=>
      Finset.disjoint_left.mp (conePathSpokes_rims_disjoint v ys hw) (hSpEq.symm ▸ h) he
    have hC : e∈conePathCore v xs :=
      hCore.symm ▸ Finset.mem_insert_of_mem (Finset.mem_union_right _ he)
    exact (Finset.mem_union.mp ((Finset.mem_insert.mp hC).resolve_left hnC)).resolve_left hnS
  have hP := indexed_path_of_same_adjacency xs ys
    (fun a b=>edge a b∈conePathRims xs) (cone_rim_adjacency_exact xs)
    (fun i=>hR (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)) hEach h0
  exact ⟨rfl,rfl,hP.heq⟩

end
end JSP960.TrueFourCycle
