module

public import BookPrivateCavitySameMStaticPathWeightBound
public import BookPrivateCavitySameMStaticMaskTransfer
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open Reservoir
variable {V : Type*} [Fintype V] [DecidableEq V]

def chordFreezeEdges {k : ℕ} (P : NumberedTipPath V k) (x y z : V) : Finset (Sym2 V) :=
  numberedSteps P∪{Sym2.mk (x,z),Sym2.mk (y,z)}

omit [Fintype V] in
theorem chordFreezeEdges_card_le {k : ℕ} (P : NumberedTipPath V k) (x y z : V) :
    (chordFreezeEdges P x y z).card ≤ k+2 := by
  have h := Finset.card_union_le (numberedSteps P) ({Sym2.mk (x,z),Sym2.mk (y,z)}:Finset (Sym2 V))
  have hb : ({Sym2.mk (x,z),Sym2.mk (y,z)}:Finset (Sym2 V)).card≤2 := by
    apply (Finset.card_insert_le _ _).trans
    simp
  rw [numberedSteps_card] at h
  unfold chordFreezeEdges
  omega

/-- The random mask only needs this set: all positive exterior path sites and the two
witness legs. Root spokes remain unobserved and are paid for by the switching bound. -/
theorem chordFreezeEdges_exposed {k : ℕ} (A : V→V→Bool)
    (hSym : ∀ x y,A x y=A y x) (b : Sym2 V→Bool) (P : NumberedTipPath V k) (x y z : V)
    (hPath : ∀ i : Fin k,A (P.tip i.castSucc) (P.tip i.succ)=true)
    (hx : A x z=true) (hy : A y z=true)
    (hMask : ∀ e∈chordFreezeEdges P x y z,b e=false) :
    chordFreezeEdges P x y z⊆fullExposedEdges A hSym b := by
  intro e he
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,hMask e he⟩
  rcases Finset.mem_union.mp he with h|h
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    exact hPath i
  · rcases Finset.mem_insert.mp h with rfl|h
    · exact hx
    · rw [Finset.mem_singleton.mp h]
      exact hy

end JSP960.BookPrivateCavity.SameM
