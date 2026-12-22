module

-- UNVERIFIED recovery draft: awaiting sole-compiler replay.
public import TrueFourCycleNativeDeclaredReverseBirths
public import TrueFourCyclePreplantedPathCore
@[expose] public section

/-! A simple labelled cone is passed to the actual effective model
with the same oriented list, exact induced support and its length
threshold. The host cardinal identity contains no approximate
subgraph matching. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookJointSurvival
open scoped List
noncomputable section

private theorem wedge_adjacent_getElem_infix {p : List ℕ} {i : ℕ} (h : i+1<p.length) :
    [p[i]'(by omega),p[i+1]]<:+:p := by
  refine ⟨p.take i,p.drop (i+2),?_⟩
  have hLe : i<p.length := by omega
  have hEq := List.take_append_drop i p
  rw [List.drop_eq_getElem_cons hLe,List.drop_eq_getElem_cons h] at hEq
  simpa only [List.cons_append,List.nil_append,List.append_assoc] using hEq

set_option maxHeartbeats 13500000 in
theorem physical_open_list_eq_indexed_wedge_cone
    (G : Finset Edge) (v r s : ℕ) (p : List ℕ)
    (hLen : 3≤p.length) (hN : p.Nodup) (hv : v∉p)
    (hr : p.head?=some r) (hs : p.getLast?=some s)
    (hSp : ∀ x∈p,edge v x∈G) (hClose : edge r s∈G)
    (hChain : p.IsChain (fun x y=>edge x y∈G))
    (hSize : (within (insert v p.toFinset) G).card=2*p.length) :
    ∃ (L : ℕ) (xs : Fin (L+1)↪ℕ),
      2≤L ∧ L+1=p.length ∧ (∀ i,v≠xs i) ∧ xs 0=r ∧ xs (Fin.last L)=s ∧
      conePathVertices v xs=insert v p.toFinset ∧
      within (conePathVertices v xs) G=conePathCore v xs := by
  classical
  let L := p.length-1
  have hL : L+1=p.length := by dsimp [L]; omega
  have hL' : 2≤L := by dsimp [L]; omega
  let xs : Fin (L+1)↪ℕ := ⟨fun i=>p.get (Fin.cast hL i),
    (List.nodup_iff_injective_get.mp hN).comp (Fin.cast_injective hL)⟩
  have hM (i : Fin (L+1)) : xs i∈p := List.get_mem _ _
  have hvx (i : Fin (L+1)) : v≠xs i := fun he=>hv (he.symm ▸ hM i)
  have hR : xs 0=r := by
    change p[0]'(by omega)=r
    rw [List.head?_eq_getElem?,List.getElem?_eq_getElem (by omega),Option.some.injEq] at hr
    exact hr
  have hS : xs (Fin.last L)=s := by
    change p[L]'(by omega)=s
    rw [List.getLast?_eq_getElem?,show p.length-1=L from rfl,
      List.getElem?_eq_getElem (by omega),Option.some.injEq] at hs
    exact hs
  have hSuf : conePathVertices v xs=insert v p.toFinset := by
    unfold conePathVertices
    congr 1
    ext a
    constructor
    · intro ha
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
      exact List.mem_toFinset.mpr (hM i)
    · intro ha
      obtain ⟨i,hi,h'i⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp ha)
      exact Finset.mem_image.mpr ⟨⟨i,by omega⟩,Finset.mem_univ _,h'i⟩
  refine ⟨L,xs,hL',hL,hvx,hR,hS,hSuf,?_⟩
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro e he
    rw [hSuf]
    rcases Finset.mem_insert.mp he with hE|hE
    · have hEq : e=edge r s := hE.trans (by rw [conePathClosure,hR,hS])
      rw [hEq]
      apply enrolled_pair_in_within hClose
      · exact Finset.mem_insert_of_mem (List.mem_toFinset.mpr (hR ▸ hM 0))
      · exact Finset.mem_insert_of_mem (List.mem_toFinset.mpr (hS ▸ hM (Fin.last L)))
    · rcases Finset.mem_union.mp hE with hSp'|hRi
      · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hSp'
        exact enrolled_pair_in_within (hSp _ (hM i)) (Finset.mem_insert_self _ _)
          (Finset.mem_insert_of_mem (List.mem_toFinset.mpr (hM i)))
      · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hRi
        have hPair : [xs i.castSucc,xs i.succ]<:+:p := by
          exact wedge_adjacent_getElem_infix (show i.val+1<p.length by have := i.isLt; omega)
        have hEdge := (List.isChain_cons_cons.mp (hChain.infix hPair)).1
        exact enrolled_pair_in_within hEdge
          (Finset.mem_insert_of_mem (List.mem_toFinset.mpr (hM i.castSucc)))
          (Finset.mem_insert_of_mem (List.mem_toFinset.mpr (hM i.succ)))
  · rw [conePathCore_card v xs hvx (by omega),hSuf,hSize]
    omega

end
end JSP960.TrueFourCycle

