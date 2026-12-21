module

public import SATEnergyActualRootReindex
public import SATEnergyIidLabelRead
@[expose] public section

/-!
# A physical permutation of the opposite-sign list

The opposite-sign label indices are transported by exactly the same
permutation as their complete histories. Every other address, including
the root and all nonexistent addresses, is fixed. Thus the true
soft-root trace and vacancy are invariant under a physical occurrence
being moved to the last slot.
-/
noncomputable section
open scoped Classical
open MeasureTheory ProbabilityTheory Filter Response.ER Finset
namespace Response.SATModel.EnergyBridge

def reindexOppStar (p : WholeStar) (π : Equiv.Perm (Fin p.1.1)) : WholeStar :=
  (⟨p.1.1,p.1.2 ∘ π⟩,p.2)

theorem oppReindex_count (p : WholeStar) (π : Equiv.Perm (Fin p.1.1)) (s : Bool) :
    (actualArm (gatherStar (reindexOppStar p π)) s).1 = (actualArm (gatherStar p) s).1 := by
  cases s <;> rfl

def oppReindex_nat (n : ℕ) (π : Equiv.Perm (Fin n)) (j : ℕ) : ℕ :=
  if h : j<n then (π ⟨j,h⟩).val else j

theorem oppReindex_nat_symm (n : ℕ) (π : Equiv.Perm (Fin n)) (j : ℕ) :
    oppReindex_nat n π.symm (oppReindex_nat n π j) = j := by
  by_cases h : j<n
  · have he : oppReindex_nat n π j = (π ⟨j,h⟩).val := dite_eq_left h
    rw [he]
    rw [oppReindex_nat,dite_eq_left (π ⟨j,h⟩).isLt]
    exact congrArg Fin.val (π.symm_apply_apply ⟨j,h⟩)
  · simp [oppReindex_nat,h]

def oppReindex_address (n : ℕ) (π : Equiv.Perm (Fin n)) : TapeAddress → TapeAddress
  | [] => []
  | (s,j,b)::l => (s,if s then oppReindex_nat n π j else j,b)::l

theorem oppReindex_address_inj (n : ℕ) (π : Equiv.Perm (Fin n)) :
    Function.Injective (oppReindex_address n π) := by
  have hl : Function.LeftInverse (oppReindex_address n π.symm) (oppReindex_address n π) := by
    intro a
    cases a with
    | nil => rfl
    | cons h l =>
      rcases h with ⟨s,j,b⟩
      cases s <;> simp [oppReindex_address,oppReindex_nat_symm]
  exact hl.injective

def oppReindexLabels (n : ℕ) (π : Equiv.Perm (Fin n)) (Z : HalfClockLabels) : HalfClockLabels :=
  (fun a => Z.1 (oppReindex_address n π a),fun a => Z.2 (oppReindex_address n π a))

def oppReindexFin (p : WholeStar) (π : Equiv.Perm (Fin p.1.1)) (s : Bool) :
    Fin (actualArm (gatherStar (reindexOppStar p π)) s).1 ≃ Fin (actualArm (gatherStar p) s).1 := by
  cases s
  · exact Equiv.refl _
  · exact π

def oppReindexChild (p : WholeStar) (π : Equiv.Perm (Fin p.1.1))
    (c : PhysicalChildIndex (gatherStar (reindexOppStar p π))) : PhysicalChildIndex (gatherStar p) :=
  ⟨c.1,oppReindexFin p π c.1 c.2.1,c.2.2⟩

def oppReindexReports (p : WholeStar) (π : Equiv.Perm (Fin p.1.1)) (r : ChildHistoryFamily (gatherStar p)) :
    ChildHistoryFamily (gatherStar (reindexOppStar p π)) :=
  fun c => r (oppReindexChild p π c)

theorem oppReindexChild_bare (p : WholeStar) (π : Equiv.Perm (Fin p.1.1))
    (c : PhysicalChildIndex (gatherStar (reindexOppStar p π))) :
    indexedPhysicalHalf (gatherStar (reindexOppStar p π)) c =
      indexedPhysicalHalf (gatherStar p) (oppReindexChild p π c) := by
  rcases c with ⟨s,j,b⟩
  cases s
  · change wholeChild (false,j.val,b) (gatherStar (reindexOppStar p π)) =
      wholeChild (false,j.val,b) (gatherStar p)
    have hj : j.val < p.2.1 := j.isLt
    exact (wholeChild_recovers (reindexOppStar p π) (false,j.val,b) hj).trans
      (wholeChild_recovers p (false,j.val,b) hj).symm
  · change wholeChild (true,j.val,b) (gatherStar (reindexOppStar p π)) =
      wholeChild (true,(π j).val,b) (gatherStar p)
    have hj : j.val < p.1.1 := j.isLt
    exact (wholeChild_recovers (reindexOppStar p π) (true,j.val,b) hj).trans
      (wholeChild_recovers p (true,(π (⟨j.val,hj⟩ : Fin p.1.1)).val,b) (π _).isLt).symm

theorem oppReindexChild_label (p : WholeStar) (π : Equiv.Perm (Fin p.1.1)) (Z : HalfClockLabels)
    (c : PhysicalChildIndex (gatherStar (reindexOppStar p π))) :
    labelBelow (oppReindexLabels p.1.1 π Z) (physicalChildAddress _ c) =
      labelBelow Z (physicalChildAddress _ (oppReindexChild p π c)) := by
  rcases c with ⟨s,j,b⟩
  cases s
  · rfl
  · unfold labelBelow oppReindexLabels physicalChildAddress oppReindex_address oppReindexChild oppReindexFin
    have hj : j.val < p.1.1 := j.isLt
    simp only [ite_true,oppReindex_nat,dite_eq_left hj]
    rfl

def oppReindex_preserves_trace_input (p : WholeStar) (π : Equiv.Perm (Fin p.1.1))
    (r : ChildHistoryFamily (gatherStar p)) (Z : HalfClockLabels) :
    RootSlotReindex (gatherStar (reindexOppStar p π)) (gatherStar p)
      (oppReindexReports p π r) r (oppReindexLabels p.1.1 π Z) Z := by
  refine ⟨oppReindexFin p π,fun _ => rfl,?_⟩
  intro s j b
  change (r (oppReindexChild p π (starChildAt _ s j b)),labelBelow _ _) =
    (r (oppReindexChild p π (starChildAt _ s j b)),labelBelow _ _)
  exact Prod.ext rfl (oppReindexChild_label p π Z _)

theorem oppReindex_trueA (p : WholeStar) (π : Equiv.Perm (Fin p.1.1)) :
    (bareArmValue (actualArm (gatherStar (reindexOppStar p π)) true)).val =
      (bareArmValue (actualArm (gatherStar p) true)).val := by
  let ratio := fun e : WholeClauseHalf => 1-(e.1 0).val*(e.2 0).val
  change (∏ j : Fin p.1.1,ratio (p.1.2 (π j))) = ∏ j : Fin p.1.1,ratio (p.1.2 j)
  exact Equiv.prod_comp π (fun j => ratio (p.1.2 j))

theorem oppReindex_trueD (p : WholeStar) (π : Equiv.Perm (Fin p.1.1)) :
    (bareArmValue (actualArm (gatherStar (reindexOppStar p π)) false)).val =
      (bareArmValue (actualArm (gatherStar p) false)).val := rfl

theorem oppReindex_normalizer (p : WholeStar) (π : Equiv.Perm (Fin p.1.1)) :
    windowNormalizer (gatherStar (reindexOppStar p π)) = windowNormalizer (gatherStar p) := by
  unfold windowNormalizer
  rw [oppReindex_trueA,oppReindex_trueD]

#print axioms oppReindex_preserves_trace_input
#print axioms oppReindex_normalizer
end Response.SATModel.EnergyBridge
