module

public import TrueFourCycleIndependentOffNativeMultipleRepeatEqualActualTail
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
  have hSplit : A∪(U\A)=U := by
    ext x
    simp only [mem_union,mem_sdiff]
    exact ⟨fun h=>h.elim (hAU ·) And.left,
      fun hx=>by by_cases ha : x∈A; exact Or.inl ha; exact Or.inr ⟨hx,ha⟩⟩
  have hDis : Disjoint A (U\A) := by
    rw [Finset.disjoint_left]
    exact fun x hx hy => (mem_sdiff.mp hy).2 hx
  have hAdd : A.card+(U\A).card=U.card := by
    rw [←Finset.card_union_of_disjoint hDis,hSplit]
  have hImage : (U.image f).card ≤ (A.image f).card+(U\A).card := by
    calc
      (U.image f).card = ((A∪(U\A)).image f).card :=
        congrArg (fun Q : Finset X => (Q.image f).card) hSplit.symm
      _ ≤ (A.image f).card+(U\A).card := by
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
  by_cases hOne : loss=1 <;> by_cases hTwo : loss=2 <;>
    cases shared <;> cases equal <;> simp [offNativeForkRepeatBin,hOne,hTwo]
  all_goals first | omega | (have hEq := hDisEq rfl rfl; omega)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
