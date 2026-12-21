module

public import TrueFourCycleIndependentOffShortCanonicalInjectivitySplit
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical
noncomputable section

/-- Exact relabel deficiency change under grafting, in the same literal
footprints already used for the injective split. In particular no
additional old trunk contact can fit into a local sole-alias budget. -/
theorem off_short_native_defect_additive {G : Graph} {T : Finset Offer}
    (F U : Finset ℕ) (φ ψ : ℕ→ℕ)
    (B : List (OffFreshBackwardMove G T)) (s : OffFreshBackwardState G)
    (hFormal : F.card=U.card+B.length)
    (hLocal : U.image ψ=s.2)
    (hRead : F.image φ=s.2∪(offNativeBackwardNewLabels s B).toFinset) :
    F.card-(F.image φ).card =
      (U.card-(U.image ψ).card)+offBirthRepeats s.2 (offNativeBackwardNewLabels s B) := by
  have hU : (U.image ψ).card≤U.card := Finset.card_image_le
  have hF : (F.image φ).card≤F.card := Finset.card_image_le
  let labels := offNativeBackwardNewLabels s B
  let read := s.2 ∪ labels.toFinset
  have hRead' : F.image φ = read := hRead
  have hCount : offBirthRepeats s.2 labels + (F.image φ).card = s.2.card + B.length := by
    letI : DecidableEq ℕ := Classical.decEq _
    have hReadEq : s.2 ∪ labels.toFinset = read := by
      ext x
      simp [read]
    have hB := off_birth_repeats_exact labels s.2
    change offBirthRepeats s.2 labels + (s.2 ∪ labels.toFinset).card =
      s.2.card + labels.length at hB
    rw [hReadEq, ←hRead',
      show labels.length = B.length from off_native_backward_new_label_length B s] at hB
    exact hB
  change offBirthRepeats s.2 (offNativeBackwardNewLabels s B) + (F.image φ).card =
    s.2.card + B.length at hCount
  have hLocalCard : (U.image ψ).card = s.2.card := congrArg Finset.card hLocal
  omega

theorem off_short_native_sole_alias_factor {G : Graph} {T : Finset Offer}
    (F U : Finset ℕ) (φ ψ : ℕ→ℕ)
    (B : List (OffFreshBackwardMove G T)) (s : OffFreshBackwardState G)
    (hFormal : F.card=U.card+B.length)
    (hLocal : U.image ψ=s.2)
    (hRead : F.image φ=s.2∪(offNativeBackwardNewLabels s B).toFinset)
    (hPositive : 0<U.card-(U.image ψ).card) :
    F.card-(F.image φ).card=1 ↔
      U.card-(U.image ψ).card=1 ∧ ∀ j,¬offFreshActualBadLabelAt s B j := by
  rw [off_short_native_defect_additive F U φ ψ B s hFormal hLocal hRead,
    ←off_native_backward_zero_repeats_iff]
  omega

end
end JSP960.TrueFourCycle
