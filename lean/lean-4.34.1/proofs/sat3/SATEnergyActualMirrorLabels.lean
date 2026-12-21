module

public import SATEnergyActualSoftReflectionLaw
public import SATEnergyActualAskUnion
@[expose] public section

/-!
# The true product labels are invariant under reversing root proposals

Only the root's ternary proposal is reversed. Descendant labels, the
root tie bit, and its fallback remain unchanged. This literal change of
coordinates does not reroll any part of the selected subtree.
-/
noncomputable section
open scoped Classical ENNReal
open MeasureTheory ProbabilityTheory Finset Response.ER Response.ER.Probe Response.SATGraph
namespace Response.SATModel.EnergyBridge

section Product
variable {ι : Type*} {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    (f : ∀ i,X i → X i) (hf : ∀ i,MeasurePreserving (f i) (μ i) (μ i))

include hf in
theorem iid_coordinate_preserving :
    MeasurePreserving (fun x : ∀ i,X i => fun i => f i (x i)) (Measure.infinitePi μ) (Measure.infinitePi μ) := by
  let F := fun x : ∀ i,X i => fun i => f i (x i)
  have hF : Measurable F := Measurable.of_eval (fun i => (hf i).measurable.comp (measurable_pi_apply i))
  refine ⟨hF,Measure.eq_infinitePi μ (fun s t ht => ?_)⟩
  have hP : F ⁻¹' Set.pi (↑s : Set ι) t = Set.pi (↑s : Set ι) (fun i => f i ⁻¹' t i) := rfl
  have hg (i : ι) (hi : i∈s) : MeasurableSet (f i ⁻¹' t i) := (ht i hi).preimage (hf i).measurable
  rw [Measure.map_apply hF (MeasurableSet.pi s.countable_toSet (fun i hi => ht i hi)),hP,Measure.infinitePi_pi μ hg]
  apply prod_congr rfl
  intro i hi
  rw [← Measure.map_apply (hf i).measurable (ht i hi),(hf i).map_eq]
end Product

def reverseProposal (u : Option Bool × Bool) : Option Bool × Bool := (u.1.map (!·),u.2)

theorem reverseProposal_involutive : Function.Involutive reverseProposal := by
  rintro ⟨_ | b,c⟩
  · rfl
  · cases b <;> rfl

theorem reverseProposal_mass (δ : UnitInterval) :
    MeasurePreserving reverseProposal (probeMeasure (roundLabelLaw δ)) (probeMeasure (roundLabelLaw δ)) := by
  have hm : Measurable reverseProposal := measurable_of_countable _
  refine ⟨hm,Measure.ext_of_singleton (fun x => ?_)⟩
  have hs : reverseProposal ⁻¹' ({x} : Set (Option Bool × Bool)) = {reverseProposal x} := by
    ext y
    change reverseProposal y = x ↔ y = reverseProposal x
    exact ⟨fun h => (reverseProposal_involutive y).symm.trans (congrArg reverseProposal h),
      fun h => (congrArg reverseProposal h).trans (reverseProposal_involutive x)⟩
  rw [Measure.map_apply hm (measurableSet_singleton x),hs,probeMeasure_apply,probeMeasure_apply]
  have he (z : Option Bool × Bool) :
      Probe.avg (roundLabelLaw δ) (fun a => @ite ℝ (a ∈ ({z} : Set (Option Bool × Bool))) (Classical.propDecidable _) 1 0) =
      (roundLabelLaw δ).w z := by
    unfold Probe.avg
    simp [mul_ite]
  have hc : (roundLabelLaw δ).w (reverseProposal x) = (roundLabelLaw δ).w x := by
    rcases x with ⟨_ | b,c⟩
    · rfl
    · cases b <;> rfl
  exact congrArg ENNReal.ofReal ((he _).trans (hc.trans (he _).symm))

def reverseTemporal (x : ℕ → Option Bool × Bool) (t : ℕ) : Option Bool × Bool :=
  reverseProposal (x t)

theorem reverseTemporal_law (δ : UnitInterval) :
    MeasurePreserving reverseTemporal (temporalSiteLabels δ) (temporalSiteLabels δ) :=
  iid_coordinate_preserving (fun _ : ℕ => probeMeasure (roundLabelLaw δ))
    (fun _ => reverseProposal) (fun _ => reverseProposal_mass δ)

def flipOwnProposal (Z : HalfClockLabels) : HalfClockLabels :=
  (fun l => if l = [] then reverseTemporal (Z.1 l) else Z.1 l,Z.2)

theorem flipOwnProposal_law (δ : UnitInterval) :
    MeasurePreserving flipOwnProposal (isolatedLabelLaw δ) (isolatedLabelLaw δ) := by
  have h : ∀ l : TapeAddress,MeasurePreserving
      (if l=[] then reverseTemporal else id) (temporalSiteLabels δ) (temporalSiteLabels δ) := by
    intro l
    by_cases h : l=[] <;> simp only [h,ite_true,ite_false]
    · exact reverseTemporal_law δ
    · exact MeasurePreserving.id _
  have he : flipOwnProposal = Prod.map
    (fun x : TapeAddress → ℕ → Option Bool × Bool => fun l => (if l=[] then reverseTemporal else id) (x l))
    (id : (TapeAddress → Bool) → TapeAddress → Bool) := by
    funext Z
    apply Prod.ext
    · funext l
      by_cases h : l=[] <;> simp [flipOwnProposal,h]
    · rfl
  rw [he]
  exact measurePreserving_pair
    (iid_coordinate_preserving (fun _ : TapeAddress => temporalSiteLabels δ) _ h)
    (MeasurePreserving.id _)

theorem flipOwnProposal_nonroot (Z : HalfClockLabels) (l : TapeAddress) (h : l≠[]) :
    (flipOwnProposal Z).1 l = Z.1 l :=
  ite_eq_right h

theorem flipOwnProposal_at_root (Z : HalfClockLabels) (t : ℕ) :
    ((flipOwnProposal Z).1 [] t).1 = (Z.1 [] t).1.map (!·) := by
  simp [flipOwnProposal,reverseTemporal,reverseProposal]

#print axioms iid_coordinate_preserving
#print axioms flipOwnProposal_law
end Response.SATModel.EnergyBridge
