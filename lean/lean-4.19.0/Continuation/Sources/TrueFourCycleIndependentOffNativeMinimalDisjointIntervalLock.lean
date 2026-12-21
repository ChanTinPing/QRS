module

public import TrueFourCycleIndependentOffNativeOrdinaryNativeClassPartition
public import TrueFourCycleIndependentOffNativeSharedUnequalActualWordBits
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

/-- Extend a real oriented word without touching any earlier direction
slot. The retained branch order remains the one at the original root. -/
theorem off_native_oriented_prefix_read (root : Edge) (P Q : DegreeGateWord)
    (j : ℕ) (hj : j<P.length) :
    (degreeGateOrientedWords root (P++Q))[j]?=(degreeGateOrientedWords root P)[j]? := by
  induction P generalizing root j with
  | nil => simp at hj
  | cons z P ih =>
    cases j with
    | zero => simp [degreeGateOrientedWords]
    | succ j =>
      have hj' : j<P.length := by simpa using hj
      simpa [degreeGateOrientedWords] using ih
        (degreeGateOrientedNext root (degreeGateOrientedLabel root z)) j hj'

/-- Every direction on an actual arm interval is true except possibly
its first slot. The retained endpoint may differ from the anchor of
the next interval; the output still reads the full uncut word. -/
theorem off_native_atlas_actual_interval_lock
    (C : DegreeGateCoverChart) (hs : DegreeGateTreeChart C)
    (s t e : Edge) (hs₀ : s∈C.graph) (ht₀ : t∈C.graph) (he : e∈C.graph)
    (A B : List (Offer×Edge)) (hA : OffShortAtlasArm C s A t) (hB : OffShortAtlasArm C t B e)
    (x : ℕ) (hx : x∈offExposeEndpoints s) (hxKeep : ∀ p∈A,x∈offExposeEndpoints p.2)
    (root : Edge) (h0 : C.φ 0=root.1) (h1 : C.φ 1=root.2) :
    ∀ j, (degreeGateResourceAddress C hs s hs₀).length<j →
      j<(degreeGateResourceAddress C hs t ht₀).length →
      ∀ b,(degreeGateOrientedWords root (degreeGateResourceAddress C hs e he))[j]?=some b→b.2=true := by
  intro j hj₁ hj₂ b hb
  have hWhole := off_short_actual_atlas_arm_address C hs t e B hB ht₀ he
  rw [hWhole,off_native_oriented_prefix_read _ _ _ j hj₂] at hb
  exact off_native_actual_word_forced_after_prefix C hs s t hs₀ ht₀ A hA x hx hxKeep
    root h0 h1 j hj₁ b hb

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
