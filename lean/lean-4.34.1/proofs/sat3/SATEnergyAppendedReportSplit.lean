module

public import SATEnergyMarkedRelayThreeInputs
@[expose] public section

/-!
# Exact split of the true raw child law at an appended clause

The two marked physical positions are precisely the two indices absent
from the kept star. Reindexing the one true raw product experiment
gives independent old-star histories and the two genuine conditional
marks of the new pair, before the parent selection.
-/
noncomputable section
open scoped Classical ENNReal
open MeasureTheory ProbabilityTheory Filter
namespace Response.SATModel.EnergyBridge

def appendedIndex (p : WholeStar) (e : WholeClauseHalf) :
    PhysicalChildIndex (gatherStar p) ⊕ Bool → PhysicalChildIndex (gatherStar (appendOpposite p e))
  | .inl c => extendKeptChild p e c
  | .inr b => appendedChildAt p e b

theorem extendKeptChild_inj (p : WholeStar) (e : WholeClauseHalf) :
    Function.Injective (extendKeptChild p e) := by
  intro x y h
  apply physicalChildAddress_injective (gatherStar p)
  have he := congrArg (physicalChildAddress (gatherStar (appendOpposite p e))) h
  simpa only [extendKeptChild_address] using he

theorem appendedChildAt_inj (p : WholeStar) (e : WholeClauseHalf) :
    Function.Injective (appendedChildAt p e) := by
  intro x y h
  exact congrArg (fun c : PhysicalChildIndex (gatherStar (appendOpposite p e)) => c.2.2) h

theorem appendIndices_distinct (p : WholeStar) (e : WholeClauseHalf)
    (c : PhysicalChildIndex (gatherStar p)) (b : Bool) :
    extendKeptChild p e c ≠ appendedChildAt p e b := by
  intro h
  rcases c with ⟨s,j,d⟩
  have he := congrArg (physicalChildAddress (gatherStar (appendOpposite p e))) h
  rw [extendKeptChild_address] at he
  have h1 : s=true := congrArg Prod.fst he
  have h2 : j.val=p.1.1 := congrArg (fun a : HalfAddress => a.2.1) he
  subst s
  have hj : j.val < p.1.1 := j.isLt
  rw [h2] at hj
  exact (lt_irrefl p.1.1) hj

theorem appendedIndex_bijective (p : WholeStar) (e : WholeClauseHalf) :
    Function.Bijective (appendedIndex p e) := by
  constructor
  · intro x y h
    cases x with
    | inl c =>
      cases y with
      | inl d => exact congrArg Sum.inl (extendKeptChild_inj p e h)
      | inr b => exact (appendIndices_distinct p e c b h).elim
    | inr b =>
      cases y with
      | inl c => exact (appendIndices_distinct p e c b h.symm).elim
      | inr d => exact congrArg Sum.inr (appendedChildAt_inj p e h)
  · rintro ⟨s,j,b⟩
    by_cases hj : j.val < (actualArm (gatherStar p) s).1
    · refine ⟨.inl ⟨s,⟨j.val,hj⟩,b⟩,?_⟩
      apply physicalChildAddress_injective (gatherStar (appendOpposite p e))
      rfl
    · cases s
      · exact (hj j.isLt).elim
      · have he := j.isLt
        have hJ : j.val = p.1.1 := by
          change j.val < p.1.1+1 at he
          change ¬j.val < p.1.1 at hj
          omega
        refine ⟨.inr b,?_⟩
        apply physicalChildAddress_injective (gatherStar (appendOpposite p e))
        exact Prod.ext rfl (Prod.ext hJ.symm rfl)

def appendedIndexEquiv (p : WholeStar) (e : WholeClauseHalf) :
    (PhysicalChildIndex (gatherStar p) ⊕ Bool) ≃ PhysicalChildIndex (gatherStar (appendOpposite p e)) :=
  Equiv.ofBijective (appendedIndex p e) (appendedIndex_bijective p e)

theorem appendedChild_bare (p : WholeStar) (e : WholeClauseHalf) (b : Bool) :
    indexedPhysicalHalf (gatherStar (appendOpposite p e)) (appendedChildAt p e b) =
      if b then e.2 else e.1 := by
  change wholeChild (true,p.1.1,b) (gatherStar (appendOpposite p e)) = _
  rw [wholeChild_recovers (appendOpposite p e) (true,p.1.1,b) (by
    change p.1.1 < p.1.1+1
    omega)]
  change (if b then (@Fin.lastCases p.1.1 (fun _ => WholeClauseHalf) e p.1.2 (Fin.last _)).2 else
    (@Fin.lastCases p.1.1 (fun _ => WholeClauseHalf) e p.1.2 (Fin.last _)).1) = _
  rw [Fin.lastCases_last]

def splitAppendedHistories (p : WholeStar) (e : WholeClauseHalf)
    (r : ChildHistoryFamily (gatherStar (appendOpposite p e))) :
      ChildHistoryFamily (gatherStar p) × (Bool → MarkedPath) :=
  (restrictKeptReports p e r,fun b => r (appendedChildAt p e b))

theorem splitAppendedHistories_measurable (p : WholeStar) (e : WholeClauseHalf) :
    Measurable (splitAppendedHistories p e) :=
  (Measurable.of_eval (fun c => measurable_pi_apply (extendKeptChild p e c))).prodMk
    (Measurable.of_eval (fun b => measurable_pi_apply (appendedChildAt p e b)))

theorem splitAppendedHistories_law (p : WholeStar) (e : WholeClauseHalf) :
    Measure.map (splitAppendedHistories p e) (rawChildHistories (gatherStar (appendOpposite p e))) =
      (rawChildHistories (gatherStar p)).prod
        (Measure.pi (fun b => halfFullKernel (if b then e.2 else e.1))) := by
  let I := PhysicalChildIndex (gatherStar p)
  let J := PhysicalChildIndex (gatherStar (appendOpposite p e))
  let g : (J → MarkedPath) ≃ᵐ (I ⊕ Bool → MarkedPath) :=
    MeasurableEquiv.piCongrLeft (fun _ => MarkedPath) (appendedIndexEquiv p e).symm
  let h : (I ⊕ Bool → MarkedPath) ≃ᵐ ((I → MarkedPath) × (Bool → MarkedPath)) :=
    MeasurableEquiv.sumPiEquivProdPi (fun _ => MarkedPath)
  have hg : splitAppendedHistories p e = h ∘ g := by
    funext r
    apply Prod.ext
    · funext c
      change r (extendKeptChild p e c) = g r (.inl c)
      have hgi := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => MarkedPath) (appendedIndexEquiv p e).symm r ((appendedIndexEquiv p e) (.inl c))
      rw [Equiv.symm_apply_apply] at hgi
      exact hgi.symm
    · funext b
      change r (appendedChildAt p e b) = g r (.inr b)
      have hgi := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => MarkedPath) (appendedIndexEquiv p e).symm r ((appendedIndexEquiv p e) (.inr b))
      rw [Equiv.symm_apply_apply] at hgi
      exact hgi.symm
  let μ : J → Measure MarkedPath :=
    fun j => halfFullKernel (indexedPhysicalHalf (gatherStar (appendOpposite p e)) j)
  have hm : Measure.map g (rawChildHistories (gatherStar (appendOpposite p e))) =
      Measure.pi (fun k => μ (appendedIndexEquiv p e k)) := by
    have hh := Measure.pi_map_piCongrLeft (appendedIndexEquiv p e).symm
      (μ := fun k => μ (appendedIndexEquiv p e k))
    simpa only [Equiv.apply_symm_apply,g,rawChildHistories,μ] using hh
  rw [hg,← Measure.map_map h.measurable g.measurable,hm,
    (measurePreserving_sumPiEquivProdPi (fun k => μ (appendedIndexEquiv p e k))).map_eq]
  have hLeft : (fun c : I => μ (appendedIndexEquiv p e (.inl c))) =
      (fun c : I => halfFullKernel (indexedPhysicalHalf (gatherStar p) c)) := by
    funext c
    exact congrArg halfFullKernel
      (appendOpposite_same_child p e (physicalChildAddress (gatherStar p) c) c.2.1.isLt)
  have hRight : (fun b : Bool => μ (appendedIndexEquiv p e (.inr b))) =
      (fun b : Bool => halfFullKernel (if b then e.2 else e.1)) := by
    funext b
    unfold μ
    rw [show (appendedIndexEquiv p e (.inr b)) = appendedChildAt p e b from rfl,appendedChild_bare]
  exact congrArg₂ Measure.prod
    (congrArg (fun M : I → Measure MarkedPath => Measure.pi M) hLeft)
    (congrArg (fun M : Bool → Measure MarkedPath => Measure.pi M) hRight)

#print axioms splitAppendedHistories_law
end Response.SATModel.EnergyBridge
