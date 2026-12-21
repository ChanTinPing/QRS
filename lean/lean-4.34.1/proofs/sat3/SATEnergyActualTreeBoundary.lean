module

public import SATEnergyActualBareBoundaryBits
@[expose] public section

/-!
# All actual variable addresses use strictly legal cavity normalization

The regular scalar prior excludes 1. Read any child from the actual
Poisson lists, including arbitrary fixed missing addresses. A countable
intersection handles every variable address at once. No independent
sampling after compatibility is involved.
-/
noncomputable section
open scoped Classical
open MeasureTheory Filter Response.ER Response.SATModel Response.SATGraph
namespace Response.SATModel.EnergyBridge

theorem wholeChild_phantom (a : HalfAddress) : wholeChild a phantomWindow = phantomWindow := by
  funext n
  rcases a with ⟨sg,j,side⟩
  cases sg <;> simp [wholeChild,belowRoot,phantomWindow,emptyWindow,pickCounted]

theorem wholeChild_missing (p : WholeStar) (a : HalfAddress)
    (h : ¬ a.2.1 < (if a.1 then p.1 else p.2).1) :
    wholeChild a (gatherStar p) = phantomWindow := by
  funext n
  rcases a with ⟨sg,j,side⟩
  let f : WholeClauseHalf → FieldWindow n × FieldWindow n :=
    Prod.map (fun p : WholeHalf => p n) (fun p : WholeHalf => p n)
  cases sg
  · have h' : ¬ j < p.2.1 := by simpa using h
    change pickCounted (phantomWindow n) j side (rawRead f p.2) = phantomWindow n
    unfold pickCounted
    exact dite_eq_right h'
  · have h' : ¬ j < p.1.1 := by simpa using h
    change pickCounted (phantomWindow n) j side (rawRead f p.1) = phantomWindow n
    unfold pickCounted
    exact dite_eq_right h'

theorem wholeChild_preserves_ae (a : HalfAddress) {P : WholeHalf → Prop}
    (hP : MeasurableSet {p | P p}) (h : ∀ᵐ p ∂wholeBareLaw,P p) (h0 : P phantomWindow) :
    ∀ᵐ p ∂wholeBareLaw,P (wholeChild a p) := by
  rw [← wholeStar_builds_bareLaw]
  apply (ae_map_iff gatherStar_measurable.aemeasurable (hP.preimage (wholeChild_measurable a))).mpr
  filter_upwards [wholeStar_ae_each_child hP h] with p hp
  by_cases ha : a.2.1 < (if a.1 then p.1 else p.2).1
  · have hc := wholeChild_recovers p a ha
    have ht : ∀ i : Fin (if a.1 then p.1 else p.2).1,
        P (((if a.1 then p.1 else p.2).2 i).1) ∧ P (((if a.1 then p.1 else p.2).2 i).2) := by
      cases a.1 <;> simp [hp]
    rw [hc]
    cases a.2.2
    · simp [(ht ⟨a.2.1,ha⟩).1]
    · simp [(ht ⟨a.2.1,ha⟩).2]
  · exact (wholeChild_missing p a ha).symm ▸ h0

theorem walkHalves_phantom (a : List HalfAddress) : walkHalves phantomWindow a = phantomWindow := by
  induction a with
  | nil => rfl
  | cons hd tl ih => simpa [walkHalves,wholeChild_phantom] using ih

theorem phantom_origin : phantomWindow 0 = Response.SAT.origin := by
  apply Subtype.ext
  change (1 - (∏ _ : Fin 0, (0:ℝ))) * (∏ _ : Fin 0, (0:ℝ)) /
    Response.SAT.W (∏ _ : Fin 0, (0:ℝ)) (∏ _ : Fin 0, (0:ℝ)) = 0
  simp

theorem wholeBare_every_address_interior :
    ∀ᵐ p ∂wholeBareLaw,∀ a : List HalfAddress,((walkHalves p a) 0).val < 1 := by
  rw [ae_all_iff]
  intro a
  induction a with
  | nil =>
    let Q := fun x : UnitInterval => x.val < 1
    have hm : MeasurableSet {x | Q x} := measurableSet_lt measurable_subtypeVal measurable_const
    have he : Measurable (fun p : WholeHalf => p 0) := measurable_pi_apply 0
    refine (ae_map_iff he.aemeasurable hm).mp ?_
    rw [wholeBareLaw_window]
    exact Boundary.regular.1
  | cons a l ih =>
    change ∀ᵐ p ∂wholeBareLaw,((walkHalves (wholeChild a p) l) 0).val < 1
    have hm : Measurable (fun p : WholeHalf => ((walkHalves p l) 0).val) :=
      measurable_subtypeVal.comp ((measurable_pi_apply 0).comp (walkHalves_measurable l))
    refine wholeChild_preserves_ae a (measurableSet_lt hm measurable_const) ih ?_
    rw [walkHalves_phantom,phantom_origin]
    exact zero_lt_one

theorem walkHalves_append (p : WholeHalf) (a b : List HalfAddress) :
    walkHalves p (a ++ b) = walkHalves (walkHalves p a) b := by
  induction a generalizing p with
  | nil => rfl
  | cons a l ih => exact ih (wholeChild a p)

theorem firstArm_actual_child (p : WholeHalf) (i : Fin (p 1).1.1) :
    (wholeChild (true,i.val,false) p 0) = ((p 1).1.2 i).1 := by
  simp [wholeChild,belowRoot,pickCounted,i.isLt]

theorem actual_all_cavity_boundary_bits :
    ∀ᵐ p ∂wholeBareLaw,∀ a : List HalfAddress,
    let q := walkHalves p a
    push (rootSelected (bareArmMark (q 1).1) (bareArmMark (q 1).2) neverArmHit neverArmHit)
      (fun z => decide (rootHardFalse neverArmHit neverArmHit z)) =
    booleanProbe (q 0).val (q 0).property := by
  filter_upwards [wholeBareLaw_coherent,wholeBare_every_address_interior] with p hp hi
  intro a
  dsimp only
  refine actual_whole_half_boundary_bit _ (walkHalves_coherent hp a) (fun i => ?_)
  have hh := hi (a ++ [(true,i.val,false)])
  rw [walkHalves_append] at hh
  change ((wholeChild (true,i.val,false) (walkHalves p a)) 0).val < 1 at hh
  rwa [firstArm_actual_child] at hh
#print axioms wholeChild_preserves_ae
#print axioms wholeBare_every_address_interior
#print axioms actual_all_cavity_boundary_bits
end Response.SATModel.EnergyBridge