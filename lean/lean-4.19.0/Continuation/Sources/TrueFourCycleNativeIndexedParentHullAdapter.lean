module

public import TrueFourCycleNativeParentHullDefs
public import TrueFourCycleNativeDeclaredParentSpokes
public import TrueFourCycleNativeActualOrdinaryArmInduced
public import TrueFourCycleRimParentHull
@[expose] public section

/-! Instantiate the checked indexed rim-cut hull criterion with an
actual BirthLog. The no-peak input is the literal restriction to one
earlier ordinary rim neighbor besides the old anchor. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookJointSurvival
noncomputable section

set_option maxHeartbeats 15000000 in
theorem actual_parent_hull_of_indexed_link_cut
    {m L : ℕ} (A : BirthLog m) (v : ℕ) (xs : Fin (L+1)↪ℕ) (j : Fin L)
    (hv : ∀ i,v≠xs i)
    (hI : A.initial={v,xs 0,xs (Fin.last L)})
    (hKnown : conePathVertices v xs⊆A.enrolled)
    (hClosed : ActualVertexParentClosed A (conePathVertices v xs))
    (hLink : ∀ i : Fin L,i≠j →
      ordinaryAnchorLink A.asEnrollment v (xs i.castSucc) (xs i.succ)) :
    IsActualExtraParentHull A (edge (xs j.castSucc) (xs j.succ)) (conePathVertices v xs) := by
  classical
  let S := conePathVertices v xs
  let e := edge (xs j.castSucc) (xs j.succ)
  let I := A.initial∪edgeEnds e
  let P := fun x y=>y∈A.backSlots x
  let x (i : ℕ) := if hi : i<L+1 then xs ⟨i,hi⟩ else 0
  let r := A.rank∘x
  have hX (i : Fin (L+1)) : x i.val=xs i := by
    unfold x
    rw [dite_eq_left i.isLt]
  have hX0 : x 0=xs 0 := hX 0
  have hXL : x L=xs (Fin.last L) := hX (Fin.last L)
  have allS (i : Fin (L+1)) : xs i∈S :=
    Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
  have hv0 : A.rank v=0 := A.initRank _ (by rw [hI]; simp)
  have hBr : {v,xs 0,xs (Fin.last L)}⊆S := by
    intro a ha
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl|rfl|rfl
    · exact Finset.mem_insert_self _ _
    · exact allS _
    · exact allS _
  have hI0 : A.initial⊆S := hI.symm ▸ hBr
  have hE0 : edgeEnds e⊆S := by
    rw [show e=edge (xs j.castSucc) (xs j.succ) from rfl,edgeEnds_edge]
    exact Finset.insert_subset_iff.mpr ⟨allS _,Finset.singleton_subset_iff.mpr (allS _)⟩
  have hS (y : ℕ) : y∈S ↔ y=v∨∃ i≤L,y=x i := by
    constructor
    · intro hy
      rcases Finset.mem_insert.mp hy with rfl|hy
      · exact .inl rfl
      · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
        exact .inr ⟨i.val,by omega,(hX i).symm⟩
    · rintro (rfl|⟨i,hi,hy⟩)
      · exact Finset.mem_insert_self _ _
      · let k : Fin (L+1) := ⟨i,by omega⟩
        have hh : x i=xs k := hX k
        rw [hy,hh]
        exact allS k
  have hOrd (i : ℕ) (hi : i<L) (hN : i≠j.val) :
      ordinaryAnchorLink A.asEnrollment v (x i) (x (i+1)) := by
    let k : Fin L := ⟨i,hi⟩
    have hk : k≠j := fun h=>hN (congrArg Fin.val h)
    have hXi : x i=xs k.castSucc := hX k.castSucc
    have hXj : x (i+1)=xs k.succ := hX k.succ
    rw [hXi,hXj]
    exact hLink k hk
  have hLeft : r 0=0 := by
    change A.rank (x 0)=0
    rw [hX0]
    exact A.initRank _ (by rw [hI]; simp)
  have hRight : r L=0 := by
    change A.rank (x L)=0
    rw [hXL]
    exact A.initRank _ (by rw [hI]; simp)
  have hPos (i : ℕ) (hi : 0 < i) (hi' : i < L) : 0 < r i := by
    let k : Fin (L+1) := ⟨i,by omega⟩
    change 0 < A.rank (x i)
    have hXi : x i=xs k := hX k
    rw [hXi]
    have hni : xs k∉A.initial := by
      rw [hI]
      simp only [Finset.mem_insert,Finset.mem_singleton]
      rintro (hk|hk|hk)
      · exact hv k hk.symm
      · have hn := congrArg Fin.val (xs.injective hk)
        change i=0 at hn
        omega
      · have hn := congrArg Fin.val (xs.injective hk)
        change i=L at hn
        omega
    obtain ⟨z,hz⟩ := enrolled_nonseed_born A (hKnown (allS k)) hni
    exact hz ▸ A.freshRank z
  have hHull : RimParentHull P (I : Set ℕ) (S : Set ℕ) := by
    apply indexed_rim_cut_parent_hull P x r L j.val v (S : Set ℕ) (I : Set ℕ) j.isLt
    · exact Set.ext hS
    · exact Finset.union_subset hI0 hE0
    · intro z w hz hw
      exact hClosed z hz hw
    · refine ⟨Finset.mem_union_left _ (by rw [hI]; simp),?_,?_⟩
      · have hXi : x j.val=xs j.castSucc := hX j.castSucc
        rw [hXi]
        exact Finset.mem_union_right _ (by simp [e])
      · have hXj : x (j.val+1)=xs j.succ := hX j.succ
        rw [hXj]
        exact Finset.mem_union_right _ (by simp [e])
    · exact hLeft
    · exact hRight
    · exact hPos
    · intro i hi hn
      exact (ordinaryAnchorLink_strict (hOrd i hi hn)).elim ne_of_lt (fun h=>ne_of_gt h)
    · intro i hi hn hn' h₀ h₁
      have hEq := ordinaryAnchorLink_earlier_unique hv0 (hOrd i (by omega) hn)
        (ordinaryAnchorLink_symm A.asEnrollment v (hOrd (i+1) hi hn')) h₀ h₁
      let a : Fin (L+1) := ⟨i,by omega⟩
      let b : Fin (L+1) := ⟨i+2,by omega⟩
      have hXa : x i=xs a := hX a
      have hXb : x (i+2)=xs b := hX b
      rw [hXa,hXb] at hEq
      have hNe := congrArg Fin.val (xs.injective hEq)
      dsimp [a,b] at hNe
      omega
    · intro i hi hn hR
      have hs := ordinary_anchor_link_is_two_actual_backslots hv0 ⟨hOrd i hi hn,hR⟩
      change x i∈A.backSlots (x (i+1))
      change A.backSlots (x (i+1))={v,x i} at hs
      rw [hs]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    · intro i hi hn hR
      have hs := ordinary_anchor_link_is_two_actual_backslots hv0
        ⟨ordinaryAnchorLink_symm A.asEnrollment v (hOrd i hi hn),hR⟩
      change x (i+1)∈A.backSlots (x i)
      change A.backSlots (x i)={v,x (i+1)} at hs
      rw [hs]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  refine ⟨hI0,hE0,hClosed,?_⟩
  intro U hIU hEU hU
  exact hHull.2.2 (U : Set ℕ) (Finset.union_subset hIU hEU) (fun {z w} hz hw=>hU z hz hw)

end
end JSP960.TrueFourCycle
