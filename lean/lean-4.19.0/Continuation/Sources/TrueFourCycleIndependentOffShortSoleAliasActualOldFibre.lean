module

public import TrueFourCycleIndependentOffShortSoleAliasActualFixedWheelWidth
public import TrueFourCycleIndependentOffShortSoleAliasOldAbsoluteCell
public import TrueFourCycleIndependentOffShortTrueWeightedPivotCap
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

/-- In a fixed oriented wheel/pivot/trunk fibre, encode the actual old
type once. This is a cardinal bound on the original marked objects,
not a bound on the image after forgetting the original mark. -/
theorem off_short_actual_old_fibre_card
    (A : Finset DegreeGateHostMarkedObject) (U : Finset ℕ)
    (x y : ℕ) (tip : DegreeGateHostMarkedObject → ℕ)
    (hRead : ∀ z∈A, faceVerts z.2.2 = {x,y,tip z})
    (hOld : ∀ z∈A, tip z∈U)
    (hWord : ∀ z∈A,∀ z'∈A,z.1=z'.1 ∧ z.2.1=z'.2.1) :
    A.card ≤ U.card := by
  have hInj : Set.InjOn tip (↑A : Set DegreeGateHostMarkedObject) := by
    intro z hz w hw h
    obtain ⟨he,hW⟩ := hWord z hz w hw
    have ht : z.2.2=w.2.2 := offer_eq_of_verts_eq
      ((hRead z hz).trans (by rw [h]; exact (hRead w hw).symm))
    exact Prod.ext he (Prod.ext hW ht)
  have hImage : A.image tip ⊆ U := by
    intro i hi
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hi
    exact hOld z hz
  calc
    A.card = (A.image tip).card := (Finset.card_image_iff.mpr hInj).symm
    _ ≤ U.card := Finset.card_le_card hImage

/-- Three pivot tags, each carrying one complete backward column.
The live-bank indicator is outside the trunk sum: this inequality
does not assume independence of the wheel and the backward word. -/
theorem off_short_actual_old_paid_bank
    (N u : ℕ) (G : Graph) (shared : Bool)
    (M C : ℝ)
    (B : (Fin (u+1)→Fin N) → Fin 3 → ℝ)
    (hB : ∀ q j, B q j ≤ M*C) :
    (∑ q∈offShortAliasFixedLiveWheelBank N u shared,
      hostSeedIndicator (offShortAliasFixedSeed N u shared q) G * (∑ j : Fin 3, B q j))
      ≤ (3*(M*C))*(∑ q∈offShortAliasFixedLiveWheelBank N u shared,
        hostSeedIndicator (offShortAliasFixedSeed N u shared q) G) := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro q _
  rw [mul_comm (3*(M*C)) (hostSeedIndicator (offShortAliasFixedSeed N u shared q) G)]
  apply mul_le_mul_of_nonneg_left
  · calc
      _ ≤ ∑ _j : Fin 3, M*C := Finset.sum_le_sum (fun j _=>hB q j)
      _ = _ := by simp
  · unfold hostSeedIndicator
    split <;> norm_num

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
