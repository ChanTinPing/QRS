module

public import Response.SAT.Positive
@[expose] public section
open MeasureTheory
noncomputable section
namespace Response.SAT.End
open ER (UnitInterval Law)

def off : UnitInterval := ⟨0,by simp⟩
def bit (x : ℝ) := x = 0 ∨ x = 1

def side (ρ : Law) (w : UnitInterval → ℝ) (b : UnitInterval) :=
  (byWeight ρ.toMeasure w).map (fun x => (x,b))

def reveal (ρ : Law) :=
  side ρ (fun x => 1-x.val) off + side ρ (fun x => x.val) fullValue

theorem side_finite (ρ : Law) {w : UnitInterval → ℝ} (hw : Continuous w)
    (b : UnitInterval) : IsFiniteMeasure (side ρ w b) := by
  have : IsFiniteMeasure (byWeight ρ.toMeasure w) :=
    isFiniteMeasure_withDensity_ofReal (compact_int hw).2
  unfold side
  infer_instance

instance finite (ρ : Law) : IsFiniteMeasure (reveal ρ) := by
  have := side_finite ρ (w := fun x => 1-x.val) (by fun_prop) off
  have := side_finite ρ (w := fun x => x.val) (by fun_prop) fullValue
  unfold reveal
  infer_instance

theorem expect (ρ : Law) {f : Input → ℝ} (hf : Continuous f) :
    (∫ p, f p ∂reveal ρ) =
    ∫ x, ((1-x.val)*f (x,off)+x.val*f (x,fullValue)) ∂ρ.toMeasure := by
  have := side_finite ρ (w := fun x => 1-x.val) (by fun_prop) off
  have := side_finite ρ (w := fun x => x.val) (by fun_prop) fullValue
  rw [reveal,integral_add_measure (compact_int hf) (compact_int hf)]
  unfold side
  rw [integral_map (by fun_prop) hf.aestronglyMeasurable,
    integral_map (by fun_prop) hf.aestronglyMeasurable,
    weighted _ (by fun_prop) (fun x => sub_nonneg.mpr x.property.2),
    weighted _ (by fun_prop) (fun x => x.property.1),
    integral_add (compact_int (by fun_prop)) (compact_int (by fun_prop))]

instance prob (ρ : Law) : IsProbabilityMeasure (reveal ρ) := by
  have he := expect ρ (f := fun _ => 1) continuous_const
  simp only [mul_one,sub_add_cancel,integral_const,probReal_univ,
    smul_eq_mul] at he
  constructor
  exact (ENNReal.toReal_eq_one_iff _).mp he

def full (ρ : Law) : ChannelLaw := ⟨reveal ρ,prob ρ⟩
def blind (ρ : Law) : ChannelLaw :=
  ⟨ρ.toMeasure.map (fun x => (x,x)),by
    constructor
    rw [Measure.map_apply (by fun_prop) MeasurableSet.univ,Set.preimage_univ,measure_univ]⟩

theorem full_cal (ρ : Law) : Calibrated ρ (full ρ) := by
  intro g hg
  constructor
  · exact (expect ρ (f := fun p => g p.1) (by fun_prop)).trans
      (integral_congr_ae (Filter.Eventually.of_forall fun x => by ring))
  exact (expect ρ (f := fun p => p.2.val*g p.1) (by fun_prop)).trans
    (integral_congr_ae (Filter.Eventually.of_forall fun x => by simp [off,fullValue]))

theorem blind_cal (ρ : Law) : Calibrated ρ (blind ρ) := by
  intro g hg
  have he : (blind ρ).toMeasure = ρ.toMeasure.map (fun x => (x,x)) := rfl
  rw [he,integral_map (by fun_prop) (by fun_prop),integral_map (by fun_prop) (by fun_prop)]
  exact ⟨rfl,rfl⟩

theorem full_bit (ρ : Law) : ∀ᵐ p ∂(full ρ).toMeasure, bit p.2.val := by
  change ∀ᵐ p ∂reveal ρ, bit p.2.val
  have h (w : UnitInterval → ℝ) (b : UnitInterval) (hb : bit b.val) :
      ∀ᵐ p ∂side ρ w b, bit p.2.val :=
    (ae_map_iff (by fun_prop : AEMeasurable (fun x => (x,b)) (byWeight ρ.toMeasure w))
      (show MeasurableSet {p : Input | bit p.2.val} by
        unfold bit; exact (measurableSet_eq_fun (by fun_prop) measurable_const).union
          (measurableSet_eq_fun (by fun_prop) measurable_const))).mpr
      (Filter.Eventually.of_forall fun _ => hb)
  rw [reveal,ae_add_measure_iff]
  exact ⟨h _ off (.inl rfl),h _ fullValue (.inr rfl)⟩

theorem blind_eq (ρ : Law) : ∀ᵐ p ∂(blind ρ).toMeasure, p.2.val = p.1.val :=
  (ae_map_iff (by fun_prop : AEMeasurable (fun x => (x,x)) ρ.toMeasure)
    (show MeasurableSet {p : Input | p.2.val = p.1.val} from
      measurableSet_eq_fun (by fun_prop) (by fun_prop))).mpr
      (Filter.Eventually.of_forall fun _ => rfl)
end Response.SAT.End
