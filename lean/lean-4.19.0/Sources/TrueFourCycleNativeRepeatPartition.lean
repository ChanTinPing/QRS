module

public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset
open scoped Classical BigOperators
noncomputable section

/-- Painting a subset cannot lose more labels than painting the
whole positive support. The remaining labels contribute at most
one distinct value each. -/
theorem off_native_painted_loss_mono {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (f : X→Y) (A U : Finset X) (hAU : A⊆U) :
    A.card-(A.image f).card ≤ U.card-(U.image f).card := by
  classical
  have hSplit : A ∪ (U \ A) = U := union_sdiff_of_subset hAU
  have hCard := Finset.card_sdiff_of_subset hAU
  have hA := Finset.card_le_card hAU
  have hImage : (U.image f).card ≤ (A.image f).card + (U \ A).card := by
    calc
      _ = ((A ∪ (U \ A)).image f).card := by rw [hSplit]
      _ ≤ _ := by
        rw [Finset.image_union]
        exact (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _)
  omega

/-- Four separate formal endpoints carried by a single physical
triangle have at least one positive alias; equal actual focuses
force two. The exact-one/exact-two disjoint bins are not part of
the just-proved nonminimal shared/equal sector. -/
theorem off_native_disjoint_focus_repeat_threshold
    {X Y : Type*} [DecidableEq X] [DecidableEq Y] (paint : X→Y)
    (A U : Finset X) (T : Finset Y) (hAU : A⊆U)
    (hFour : A.card=4) (hFaces : A.image paint⊆T) (hType : T.card≤3) :
    1≤U.card-(U.image paint).card ∧
    (T.card≤2 → 2≤U.card-(U.image paint).card) := by
  have hLoss := off_native_painted_loss_mono paint A U hAU
  have hC := Finset.card_le_card hFaces
  constructor
  · omega
  · intro h
    omega

inductive OffNativeForkRepeatBin
  | sharedUnequal | sharedEqualSole | sharedEqualMulti
  | disjointUnequalMinimal | disjointUnequalMulti
  | disjointEqualMinimal | disjointEqualMulti
  deriving DecidableEq

/-- Only apply to nonnested repeated pairs. Injective and nested
sectors are classified first by the actual roster. -/
def offNativeForkRepeatBin (shared equal : Bool) (loss : ℕ) : OffNativeForkRepeatBin :=
  if shared then
    if equal then if loss=1 then .sharedEqualSole else .sharedEqualMulti
    else .sharedUnequal
  else if equal then
    if loss=2 then .disjointEqualMinimal else .disjointEqualMulti
  else if loss=1 then .disjointUnequalMinimal else .disjointUnequalMulti

theorem off_native_repeat_bin_thresholds (shared equal : Bool) (loss : ℕ)
    (hPos : 1≤loss) (hDisEq : shared=false → equal=true → 2≤loss) :
    match offNativeForkRepeatBin shared equal loss with
    | .sharedUnequal => shared=true ∧ equal=false
    | .sharedEqualSole => shared=true ∧ equal=true ∧ loss=1
    | .sharedEqualMulti => shared=true ∧ equal=true ∧ 2≤loss
    | .disjointUnequalMinimal => shared=false ∧ equal=false ∧ loss=1
    | .disjointUnequalMulti => shared=false ∧ equal=false ∧ 2≤loss
    | .disjointEqualMinimal => shared=false ∧ equal=true ∧ loss=2
    | .disjointEqualMulti => shared=false ∧ equal=true ∧ 3≤loss := by
  cases shared <;> cases equal
  · by_cases h : loss = 1
    · simp [offNativeForkRepeatBin, h]
    · simpa [offNativeForkRepeatBin, h] using (show 2 ≤ loss by omega)
  · have hTwo := hDisEq rfl rfl
    by_cases h : loss = 2
    · simp [offNativeForkRepeatBin, h]
    · simpa [offNativeForkRepeatBin, h] using (show 3 ≤ loss by omega)
  · simp [offNativeForkRepeatBin]
  · by_cases h : loss = 1
    · simp [offNativeForkRepeatBin, h]
    · simpa [offNativeForkRepeatBin, h] using (show 2 ≤ loss by omega)

end
#print axioms off_native_painted_loss_mono
#print axioms off_native_disjoint_focus_repeat_threshold
#print axioms off_native_repeat_bin_thresholds

end JSP960.BookPrivateCavity.SameM.DegreeEnergy
