module

public import BookPrivateCavitySameMStaticTrueDegreeGateSignedMiddleGeometry
public import BookPrivateCavitySameMStaticTrueDegreeGateSignedWalkRow
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

def degreeGateTripleLabelSet (N : ℕ) (G : Graph) (x y w : ℕ) : Finset ℕ :=
  (Finset.range N).filter fun z =>
    canonicalEdge x z∈G ∧ canonicalEdge y z∈G ∧ canonicalEdge w z∈G

def degreeGateMiddleRoster (R : Finset Edge) (A : Finset Offer) (e f : Edge) : Finset Edge :=
  R.filter fun g => degreeGateAdjWitness A e g ∧ degreeGateAdjWitness A f g

theorem degree_gate_middle_shared_card (N : ℕ) (G : Graph) (A : Finset Offer)
    (hA : ∀ t ∈ A, Eligible G t) (hG : ∀ e∈G,e.2<N)
    (R : Finset Edge) (x y w : ℕ) (hxy : x≠y) (hxw : x≠w) (hyw : y≠w) :
    (degreeGateMiddleRoster R A (canonicalEdge x y) (canonicalEdge x w)).card ≤
      1+(degreeGateTripleLabelSet N G x y w).card := by
  let S := degreeGateTripleLabelSet N G x y w
  have hs : degreeGateMiddleRoster R A (canonicalEdge x y) (canonicalEdge x w) ⊆
      insert (canonicalEdge y w) (S.image fun z => canonicalEdge x z) := by
    intro f hf
    obtain ⟨_,h1,h2⟩ := mem_filter.mp hf
    rcases degree_gate_middle_for_shared_endpoint G A hA x y w hxy hxw hyw f h1 h2 with h|h
    · exact mem_insert.mpr (Or.inl h)
    · obtain ⟨z,rfl,ha,hb,hc⟩ := h
      have hz : z<N := (le_max_right x z).trans_lt (hG _ ha)
      exact mem_insert_of_mem (mem_image_of_mem _ (mem_filter.mpr ⟨mem_range.mpr hz,ha,hb,hc⟩))
  change _ ≤ 1+S.card
  exact (card_le_card hs).trans ((card_insert_le ..).trans (by
    have H := card_image_le (s:=S) (f:=fun z => canonicalEdge x z)
    omega))

theorem degree_gate_middle_disjoint_card (G : Graph) (A : Finset Offer)
    (hA : ∀ t ∈ A, Eligible G t) (R : Finset Edge) (x y u v : ℕ)
    (hxu : x≠u) (hxv : x≠v) (hyu : y≠u) (hyv : y≠v) :
    (degreeGateMiddleRoster R A (canonicalEdge x y) (canonicalEdge u v)).card ≤ 4 := by
  let S : Finset Edge := {canonicalEdge x u,canonicalEdge x v,canonicalEdge y u,canonicalEdge y v}
  have hSub : degreeGateMiddleRoster R A (canonicalEdge x y) (canonicalEdge u v) ⊆ S := by
    intro f hf
    obtain ⟨_,h1,h2⟩ := mem_filter.mp hf
    exact degree_gate_middle_for_disjoint_endpoints G A hA x y u v hxu hxv hyu hyv f h1 h2
  apply (card_le_card hSub).trans
  dsimp [S]
  exact (card_insert_le ..).trans (Nat.succ_le_succ
      ((card_insert_le ..).trans (Nat.succ_le_succ
        ((card_insert_le ..).trans (by simp)))))

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
