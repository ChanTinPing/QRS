module

public import TrueFourCycleIndependentOffShortCanonicalVertices
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical
noncomputable section

/-- Split the full native injectivity test into local injectivity
and exact compatibility with the backwards chain. A collision
within the local chart cannot be made up by a later trunk birth. -/
theorem off_short_native_injectivity_split {G : Graph} {T : Finset Offer}
    (F U : Finset ℕ) (φ ψ : ℕ→ℕ)
    (B : List (OffFreshBackwardMove G T)) (s : OffFreshBackwardState G)
    (hFormal : F.card=U.card+B.length)
    (hLocal : U.image ψ=s.2)
    (hRead : F.image φ=s.2∪(offNativeBackwardNewLabels s B).toFinset) :
    F.card-(F.image φ).card=0 ↔
      U.card-(U.image ψ).card=0 ∧ ∀ j,¬offFreshActualBadLabelAt s B j := by
  have hF : (F.image φ).card≤F.card := Finset.card_image_le
  have hU : (U.image ψ).card≤U.card := Finset.card_image_le
  have hB : (F.image φ).card ≤ (U.image ψ).card+B.length := by
    rw [hRead,hLocal]
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add_left ?_ _)
    have h := (List.toFinset_card_le (l:=offNativeBackwardNewLabels s B))
    simpa only [off_native_backward_new_label_length] using h
  have hEq := off_native_backward_compatibility_card B s
  rw [←hRead,←hLocal] at hEq
  constructor
  · intro h
    have hL : (U.image ψ).card=U.card := by omega
    exact ⟨by omega,hEq.mp (by omega)⟩
  · rintro ⟨h0,h1⟩
    have h := hEq.mpr h1
    omega

end
end JSP960.TrueFourCycle
