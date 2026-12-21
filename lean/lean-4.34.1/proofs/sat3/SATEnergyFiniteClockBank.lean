module

public import SATEnergyActualProposalMeasure
public import SATEnergyIidLabelRead
@[expose] public section

/-!
# Finite label banks are literal finite readings of the same root tape

A spatial window selects distinct variable names from the marked
graph, independently of the proposal/tie/fallback tape. Reading its
first L rows has exactly the finite iid law. No independently redrawn
label is substituted for a repeated name inside the view.
-/
noncomputable section
open scoped Classical ENNReal BigOperators
open MeasureTheory Response.ER Response.SATGraph Finset
namespace Response.SATModel.EnergyBridge

theorem probeMeasure_singleton_weight {X : Type} [Fintype X] [MeasurableSpace X] [DiscreteMeasurableSpace X]
    (p : Probe.Law X) (x : X) : probeMeasure p {x} = ENNReal.ofReal (p.w x) := by
  rw [probeMeasure_apply]
  simp [Probe.avg,mul_ite]

theorem probeMeasure_iid_exact {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] (p : Probe.Law X) :
    probeMeasure (Probe.iid p I) = Measure.infinitePi (fun _ : I => probeMeasure p) := by
  rw [Measure.infinitePi_eq_pi]
  apply Measure.ext_of_singleton
  intro f
  rw [probeMeasure_singleton_weight,Measure.pi_singleton]
  simp only [probeMeasure_singleton_weight,Probe.iid]
  exact ENNReal.ofReal_prod_of_nonneg (fun i _ => p.nonneg (f i))

theorem probeMeasure_joint_independent {X Y : Type} [Fintype X] [Fintype Y]
    [MeasurableSpace X] [DiscreteMeasurableSpace X] [MeasurableSpace Y] [DiscreteMeasurableSpace Y]
    (p : Probe.Law X) (q : Probe.Law Y) :
    probeMeasure (joint p (fun _ => q)) = (probeMeasure p).prod (probeMeasure q) := by
  apply Measure.ext_of_singleton
  rintro ⟨x,y⟩
  rw [probeMeasure_singleton_weight,show { (x,y) } = ({x} : Set X) ×ˢ ({y} : Set Y) by ext z; simp,
    Measure.prod_prod,probeMeasure_singleton_weight,probeMeasure_singleton_weight]
  exact ENNReal.ofReal_mul (p.nonneg x)

variable {I : Type} [Fintype I]

abbrev FiniteClockBank (I : Type) (L : ℕ) :=
  ((I × Fin L) → Option Bool × Bool) × (I → Bool)

def finiteClockBankLaw (δ : UnitInterval) (I : Type) [Fintype I] (L : ℕ) :
    Probe.Law (FiniteClockBank I L) :=
  joint (Probe.iid (roundLabelLaw δ) (I × Fin L)) (fun _ => Probe.iid fairBitLaw I)

def readClockBank (f : I ↪ PhysicalRootVariable) (L : ℕ) (z : ClockSiteLabels) :
    FiniteClockBank I L :=
  (fun i => z.1 (f i.1) i.2.val,fun i => z.2 (f i))

theorem readClockBank_exact (δ : UnitInterval) (f : I ↪ PhysicalRootVariable) (L : ℕ) :
    Measure.map (readClockBank f L) (actualClockLabelLaw δ) = probeMeasure (finiteClockBankLaw δ I L) := by
  let g : (I × Fin L) → PhysicalRootVariable × ℕ := fun x => (f x.1,x.2.val)
  have hg : Function.Injective g := by
    intro x y h
    exact Prod.ext (f.injective (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h))
  let c := (MeasurableEquiv.curry PhysicalRootVariable ℕ (Option Bool × Bool)).symm
  let r := fun z : (PhysicalRootVariable × ℕ) → Option Bool × Bool => fun i => z (g i)
  have hr : Measurable r := Measurable.of_eval (fun i => measurable_pi_apply (g i))
  let b := fun z : PhysicalRootVariable → Bool => fun i => z (f i)
  have hb : Measurable b := Measurable.of_eval (fun i => measurable_pi_apply (f i))
  let _ : IsProbabilityMeasure (siteRowArray δ) := by unfold siteRowArray; infer_instance
  let _ : IsProbabilityMeasure fallbackArray := by unfold fallbackArray; infer_instance
  change Measure.map (Prod.map (r ∘ c) b) ((siteRowArray δ).prod fallbackArray) = _
  rw [← Measure.map_prod_map _ _ (hr.comp c.measurable) hb,
    ← Measure.map_map hr c.measurable]
  unfold siteRowArray temporalSiteLabels fallbackArray finiteClockBankLaw
  rw [show (Measure.infinitePi (fun _ : PhysicalRootVariable =>
      Measure.infinitePi (fun _ : ℕ => probeMeasure (roundLabelLaw δ)))).map c =
    Measure.infinitePi (fun _ : PhysicalRootVariable × ℕ => probeMeasure (roundLabelLaw δ)) from
      Measure.infinitePi_map_curry_symm (fun _ _ => probeMeasure (roundLabelLaw δ))]
  rw [iid_read_injective _ g hg,iid_read_injective _ (fun i : I => f i) f.injective,
    probeMeasure_joint_independent]
  simp only [probeMeasure_iid_exact]

#print axioms probeMeasure_iid_exact
#print axioms readClockBank_exact
end Response.SATModel.EnergyBridge
