module

public import TrueFourCycleIndependentOffShortNativeZeroPortEquiv
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical
noncomputable section

/-- Genuine positive local defect, without distinguishing how far into
the local words the aliased births first occurred. Distinct formal
exposing pairs cannot paint to the same actual edge injectively. -/
theorem off_short_equal_exposure_forces_local_defect
    (U A B : Finset ℕ) (ψ : ℕ→ℕ)
    (hA : A⊆U) (hB : B⊆U) (hNe : A≠B)
    (hEq : A.image ψ=B.image ψ) :
    0<U.card-(U.image ψ).card := by
  by_contra! h
  have hImage : (U.image ψ).card≤U.card := Finset.card_image_le
  have hCard : (U.image ψ).card=U.card := by omega
  have hi := Finset.card_image_iff.mp hCard
  apply hNe
  ext x
  constructor
  · intro hx
    have h := Finset.mem_image_of_mem ψ hx
    rw [hEq] at h
    obtain ⟨y,hy,he⟩ := Finset.mem_image.mp h
    exact (hi (hB hy) (hA hx) he) ▸ hy
  · intro hx
    have h := Finset.mem_image_of_mem ψ hx
    rw [←hEq] at h
    obtain ⟨y,hy,he⟩ := Finset.mem_image.mp h
    exact (hi (hA hy) (hB hx) he) ▸ hy

theorem off_short_same_physical_exposure_sole_alias
    {G : Graph} {T : Finset Offer} (D : OffShortNativeFootprintData G T)
    (A B : Finset ℕ) (hA : A⊆D.local) (hB : B⊆D.local) (hNe : A≠B)
    (hEq : A.image D.localPaint=B.image D.localPaint) :
    D.full.card-(D.full.image D.fullPaint).card=1 ↔
      D.local.card-(D.local.image D.localPaint).card=1 ∧
      ∀ j,¬offFreshActualBadLabelAt D.start D.back j :=
  off_short_native_sole_alias_factor D.full D.local D.fullPaint D.localPaint D.back D.start
    D.formal_card D.local_image D.full_image
    (off_short_equal_exposure_forces_local_defect D.local A B D.localPaint hA hB hNe hEq)

end
end JSP960.TrueFourCycle
