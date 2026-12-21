module

public import Response.SAT.GExtra
public import Response.SAT.GRooted
@[expose] public section
open MeasureTheory Real
noncomputable section
namespace Response.SAT.Frame
open ER (Law UnitInterval)

def paidPrior (ρ : Law) := byWeight ρ.toMeasure (fun x => x.val)
def paidRoot (P : Scalar) := byWeight P (fun x => √x.val)
def excess (u : Input) := √u.2.val - u.2.val
def paidExcess (M : ChannelLaw) := (byWeight M.toMeasure excess).map Prod.fst

instance (ρ : Law) : IsFiniteMeasure (paidPrior ρ) :=
  isFiniteMeasure_withDensity_ofReal (compact_int continuous_subtypeVal).2
instance (P : Scalar) [IsFiniteMeasure P] : IsFiniteMeasure (paidRoot P) :=
  isFiniteMeasure_withDensity_ofReal
    (compact_int (show Continuous (fun x : UnitInterval => √x.val) by fun_prop)).2
instance (M : ChannelLaw) : IsFiniteMeasure (paidExcess M) := by
  have : IsFiniteMeasure (byWeight M.toMeasure excess) :=
    isFiniteMeasure_withDensity_ofReal
      (compact_int (show Continuous excess by unfold excess; fun_prop)).2
  unfold paidExcess; infer_instance

theorem paid_root (P : Scalar) (n : ℕ) :
    (∫ x, powAt n x ∂paidRoot P) = ∫ x, rad n x ∂P :=
  weighted P (by fun_prop) (fun _ => sqrt_nonneg _) _

theorem paid_prior {ρ : Law} {M : ChannelLaw} (h : Calibrated ρ M) (n : ℕ) :
    (∫ x, powAt n x ∂paidPrior ρ) = mixed M 1 n := by
  rw [paidPrior,weighted _ measurable_subtypeVal (fun x => x.property.1)]
  unfold mixed
  simpa only [mono,pow_one,powAt] using (h _ (pow_char n).cont).2.symm

theorem paid_excess (M : ChannelLaw) (n : ℕ) :
    (∫ x, powAt n x ∂paidExcess M) = rooted M n - mixed M 1 n := by
  have hh (u : Input) : 0 ≤ excess u := by
    have hu := mul_le_of_le_one_left (sqrt_nonneg u.2.val) (sqrt_le_one.mpr u.2.property.2)
    rw [← sq,sq_sqrt u.2.property.1] at hu
    exact sub_nonneg.mpr hu
  rw [paidExcess,integral_map measurable_fst.aemeasurable (pow_char n).cont.aestronglyMeasurable,
    weighted _ (by unfold excess; fun_prop) hh,rooted,mixed,
    ← integral_sub (compact_int (tip_cont _)) (compact_int (mono_cont _ _))]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => by
    simp only [excess,powAt,tip,mono,pow_one,sub_mul])
end Response.SAT.Frame