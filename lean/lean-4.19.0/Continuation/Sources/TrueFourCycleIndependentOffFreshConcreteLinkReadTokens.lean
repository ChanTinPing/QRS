module

public import TrueFourCycleIndependentOffFreshTokensFromNativeAtlas
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

def offFreshLinkReads (face : ℕ→ℕ→Offer) : ℕ→List ℕ→List (Offer×ℕ)
  | _,[] => []
  | x,y::Y => (face x y,y)::offFreshLinkReads face y Y

theorem off_fresh_link_reads_realise_reverse (a x : ℕ) (face : ℕ→ℕ→Offer) (Y : List ℕ) :
    offFreshRawAnchoredWord a (offFreshLinkReads face x Y)=offFreshReverseWord a face x Y := by
  induction Y generalizing x with
  | nil => rfl
  | cons y Y ih =>
    simp only [offFreshLinkReads,offFreshReverseWord,offFreshRawAnchoredWord,List.map_cons]
    congr 1
    exact ih y

theorem off_fresh_link_reads_realise_tops (x : ℕ) (face : ℕ→ℕ→Offer) (Y : List ℕ) :
    (offFreshLinkReads face x Y).map Prod.snd=Y := by
  induction Y generalizing x with
  | nil => rfl
  | cons y Y ih => simp [offFreshLinkReads,ih]

/-- Native tokens of a concrete physical oriented link path. Clock
independence is irrelevant to decoding this catalogue membership. -/
theorem off_fresh_physical_link_read_tokens
    (G : Graph) (T : Finset Offer) (complete : ∀ τ,Eligible G τ → τ∈T)
    (a : ℕ) (base : Offer) (Y : List ℕ) :
    ∀ x, (x::Y).IsChain (offFreshPhysicalLink G a) →
      offFreshPhysicalAnchoredReads a x (offFreshLinkReads (offFreshTotalFace a base) x Y) := by
  induction Y with
  | nil => intro x _; trivial
  | cons y Y ih =>
    intro x hChain
    obtain ⟨hxy,hTail⟩ := List.isChain_cons_cons.mp hChain
    have hf := off_fresh_total_face_of_link G a base x y hxy
    have hE := off_fresh_face_exact a x y hxy.2.1.symm hxy.2.2.1.symm hxy.1
    have hL := off_fresh_face_in_live_roster G T complete a x y hxy
    dsimp only [offFreshLinkReads,offFreshPhysicalAnchoredReads]
    refine ⟨?_,?_,ih y hTail⟩
    · rw [hf]
      exact hE.2.1
    · rw [hf]
      exact Finset.mem_erase.mpr ⟨hL.2.2.2,List.mem_toFinset.mpr hL.2.2.1⟩

#print axioms off_fresh_physical_link_read_tokens
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
