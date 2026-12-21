module

public import BookPrivateCavitySameMStaticRowComponents
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open Reservoir
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
theorem rowXorNeighbors_symm (A : V→V→Bool) (X : RowState V)
    (hSym : ∀ x y,A x y=A y x) : ∀ x y,y∈rowXorNeighbors A X x→x∈rowXorNeighbors A X y := by
  intro x y h
  obtain ⟨hx,hy,he⟩ := (mem_rowXorNeighbors A X x y).mp h
  exact (mem_rowXorNeighbors A X y x).mpr ⟨hy,hx,(hSym x y) ▸ he⟩

omit [DecidableEq V] in
theorem rowXorNeighbors_loopless (A : V→V→Bool) (X : RowState V)
    (hLoop : ∀ x,A x x=false) : ∀ x,x∉rowXorNeighbors A X x := by
  intro x hx
  exact Bool.noConfusion ((hLoop x).symm.trans (mem_rowXorNeighbors A X x x |>.mp hx).2.2)

noncomputable def rowXorComp (A : V→V→Bool) (X : RowState V)
    (hSym : ∀ x y,A x y=A y x) (hLoop : ∀ x,A x x=false) : V→V :=
  neighborComponent (rowXorNeighbors A X) (rowXorNeighbors_symm A X hSym) (rowXorNeighbors_loopless A X hLoop)

theorem rowXor_marked_connected_pairs_have_witness (A : V→V→Bool) (X : RowState V)
    (hSym : ∀ x y,A x y=A y x) (hLoop : ∀ x,A x x=false) (K s : ℕ)
    (hNo : ∀ x w,IsHostWalkFrom (rowXorNeighbors A X) (K+1) x w→¬w.Nodup)
    (f : Fin s→V×V)
    (hX : ∀ i,rowExclusive X (f i).1)
    (hComp : ∀ i,rowXorComp A X hSym hLoop (f i).1=rowXorComp A X hSym hLoop (f i).2) :
    ∃ S : Finset V,S.card≤s ∧ ∃ ks : List ℕ,ks.length=2*s ∧ ks.sum≤2*s*K ∧
    ∃ ps∈forestAttachmentRoster (rowXorNeighbors A X) ks S,
      (∀ i,(f i).1∈forestTouched S ps ∧ (f i).2∈forestTouched S ps) ∧
      (∀ z∈forestTouched S ps,rowExclusive X z) := by
  let x := fun i=>(f i).1
  let y := fun i=>(f i).2
  let S := Finset.univ.image x
  let marks := List.ofFn x ++ List.ofFn y
  have hS : S.card≤s := by simpa [S] using (Finset.card_image_le (s:=Finset.univ) (f:=x) :
    (Finset.univ.image x).card≤(Finset.univ : Finset (Fin s)).card)
  have hSx (i : Fin s) : x i∈S := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hSeed : ∀ z∈S,rowExclusive X z := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
    exact hX i
  have hMark (z : V) (hz : z∈marks) :
      ∃ k≤K,∃ w : List V, IsHostWalkFrom (rowXorNeighbors A X) k z w ∧ w.Nodup ∧ w.getLastD z∈S := by
    unfold marks at hz
    rcases List.mem_append.mp hz with hz|hz
    · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hz
      exact ⟨0,Nat.zero_le _,[x i],.zero _,by simp,hSx i⟩
    · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hz
      obtain ⟨k,hK,w,hW,hn,he⟩ := no_long_walk_gives_short_path _ (rowXorNeighbors_symm A X hSym)
        (rowXorNeighbors_loopless A X hLoop) K hNo (y i) (x i) (hComp i).symm
      exact ⟨k,hK,w,hW,hn,he ▸ hSx i⟩
  obtain ⟨ks,hL,hK,ps,hPs,hCov⟩ := marks_covered_by_forest (rowXorNeighbors A X)
    (rowXorNeighbors_symm A X hSym) marks K S hMark
  have hM : marks.length=2*s := by simp [marks]; omega
  rw [hM] at hL hK
  refine ⟨S,hS,ks,hL,hK,ps,hPs,?_,?_⟩
  · intro i
    exact ⟨hCov _ (List.mem_append.mpr (Or.inl (List.mem_ofFn.mpr ⟨i,rfl⟩))),
      hCov _ (List.mem_append.mpr (Or.inr (List.mem_ofFn.mpr ⟨i,rfl⟩)))⟩
  · exact forestTouched_valid_vertices _ _ (fun a b _ h=>(mem_rowXorNeighbors A X a b).mp h |>.2.1)
      S hSeed ks ps hPs

end JSP960.BookPrivateCavity.SameM
