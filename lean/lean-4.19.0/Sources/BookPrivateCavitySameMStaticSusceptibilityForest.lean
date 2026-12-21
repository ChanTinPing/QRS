module

public import BookPrivateCavitySameMStaticForestShortPaths
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
theorem xorNeighbors_symmetric (A : V→V→Bool) (u v : V)
    (hSym : ∀ x y,A x y=A y x) : ∀ x y,y∈xorNeighborhood A u v x→x∈xorNeighborhood A u v y := by
  intro x y h
  obtain ⟨hx,hy,he⟩ := (xor_neighborhood_mem A u v x y).mp h
  exact (xor_neighborhood_mem A u v y x).mpr ⟨hy,hx,(hSym x y) ▸ he⟩

/-- The s ordered pairs counted by susceptibility to power s select at most s seeds,
a 2s-slot bounded-length attachment forest, and 2s marks in that forest. -/
theorem marked_connected_pairs_have_witness (A : V→V→Bool) (u v : V)
    (hSym : ∀ x y,A x y=A y x) (hLoop : ∀ x,A x x=false) (K s : ℕ)
    (hNo : allSimpleXorPaths A u v (K+1)=∅)
    (x y : Fin s→V) (hx : ∀ i,xorTip A u v (x i))
    (hComp : ∀ i,physicalXorComp A u v hSym hLoop (x i)=physicalXorComp A u v hSym hLoop (y i)) :
    ∃ S : Finset V,S.card≤s ∧ ∃ ks : List ℕ,ks.length=2*s ∧ ks.sum≤2*s*K ∧
    ∃ ps∈forestAttachmentRoster (xorNeighborhood A u v) ks S,
      (∀ i,x i∈forestTouched S ps ∧ y i∈forestTouched S ps) ∧
      (∀ z∈forestTouched S ps,xorTip A u v z) := by
  let S := Finset.univ.image x
  let marks := List.ofFn x ++ List.ofFn y
  have hS : S.card≤s := by simpa [S] using (Finset.card_image_le (s:=Finset.univ) (f:=x) :
    (Finset.univ.image x).card≤(Finset.univ : Finset (Fin s)).card)
  have hSx (i : Fin s) : x i∈S := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hSeed : ∀ z∈S,xorTip A u v z := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
    exact hx i
  have hMark (z : V) (hz : z∈marks) :
      ∃ k≤K,∃ w : List V, IsHostWalkFrom (xorNeighborhood A u v) k z w ∧ w.Nodup ∧ w.getLastD z∈S := by
    unfold marks at hz
    rcases List.mem_append.mp hz with hz|hz
    · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hz
      exact ⟨0,Nat.zero_le _,[x i],.zero _,by simp,hSx i⟩
    · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hz
      obtain ⟨k,hK,w,hW,hn,he⟩ := actual_component_has_short_walk A u v hSym hLoop K hNo
        (y i) (x i) (hComp i).symm
      exact ⟨k,hK,w,hW,hn,he ▸ hSx i⟩
  obtain ⟨ks,hL,hK,ps,hPs,hCov⟩ := marks_covered_by_forest (xorNeighborhood A u v)
    (xorNeighbors_symmetric A u v hSym) marks K S hMark
  have hM : marks.length=2*s := by simp [marks]; omega
  rw [hM] at hL hK
  refine ⟨S,hS,ks,hL,hK,ps,hPs,?_,?_⟩
  · intro i
    exact ⟨hCov _ (List.mem_append.mpr (Or.inl (List.mem_ofFn.mpr ⟨i,rfl⟩))),
      hCov _ (List.mem_append.mpr (Or.inr (List.mem_ofFn.mpr ⟨i,rfl⟩)))⟩
  · exact forestTouched_valid_vertices _ _ (fun a b _ h=>(xor_neighborhood_mem A u v a b).mp h |>.2.1)
      S hSeed ks ps hPs

end JSP960.BookPrivateCavity.SameM
