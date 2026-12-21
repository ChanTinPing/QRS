module

-- UNVERIFIED recovery draft: awaiting sole-compiler replay.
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

private theorem wedge_rim_adjacency_exact {L : ℕ} (xs : Fin (L+1)↪ℕ) (i j : Fin (L+1)) :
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

set_option maxHeartbeats 12000000 in
theorem open_wedge_owner_orientation_unique
    {L M : ℕ} (v : ℕ) (xs : Fin (L+1)↪ℕ) (ys : Fin (M+1)↪ℕ)
    (hL : 2≤L) (hv : ∀ i,v≠xs i) (hw : ∀ i,v≠ys i)
    (hS : conePathVertices v xs=conePathVertices v ys)
    (hCore : conePathCore v xs=conePathCore v ys)
    (hCeq : conePathClosure ys=conePathClosure xs)
    (hFirst : coneSpoke v xs 0=coneSpoke v ys 0) :
    L=M ∧ HEq xs ys := by
  classical
  have hLen := congrArg Finset.card hS
  rw [conePathVertices_card v xs hv,conePathVertices_card v ys hw] at hLen
  have hLM : L=M := by omega
  subst M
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
  have hR : conePathRims ys⊆conePathRims xs := by
    intro e he
    have hnC : e≠conePathClosure xs := fun h=>(conePathClosure_not_rim ys (by omega)) (hCeq.symm ▸ h ▸ he)
    have hnS : e∉conePathSpokes v xs := fun h=>
      Finset.disjoint_left.mp (conePathSpokes_rims_disjoint v ys hw) (hSpEq.symm ▸ h) he
    have hC : e∈conePathCore v xs :=
      hCore.symm ▸ Finset.mem_insert_of_mem (Finset.mem_union_right _ he)
    exact (Finset.mem_union.mp ((Finset.mem_insert.mp hC).resolve_left hnC)).resolve_left hnS
  have hP := indexed_path_of_same_adjacency xs ys
    (fun a b=>edge a b∈conePathRims xs) (wedge_rim_adjacency_exact xs)
    (fun i=>hR (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)) hEach h0
  exact ⟨rfl,hP.heq⟩

end
end JSP960.TrueFourCycle
