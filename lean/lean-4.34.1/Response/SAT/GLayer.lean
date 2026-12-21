module

public import Response.SAT.GScalar
@[expose] public section
open MeasureTheory Real
open scoped ENNReal
noncomputable section
namespace Response.SAT.Frame
open ER (UnitInterval)

def conv (P Q : Scalar) := (P.prod Q).map (Function.uncurry mult)

instance (P Q : Scalar) [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    IsFiniteMeasure (conv P Q) := by unfold conv; infer_instance

def layer (P : Scalar) : ℕ → Scalar
 | 0 => Measure.dirac fullValue
 | n+1 => conv (layer P n) P

instance (P : Scalar) [IsFiniteMeasure P] (n : ℕ) : IsFiniteMeasure (layer P n) := by
  induction n with
  | zero => rw [layer]; infer_instance
  | succ n ih => rw [layer]; infer_instance

def LiveAt (P : Scalar) := ∀ᵐ x ∂P, 0 < x.val

theorem LiveAt.layer_pos {P : Scalar} [IsFiniteMeasure P] (hp : LiveAt P) (n : ℕ) :
    LiveAt (layer P n) := by
  induction n with
  | zero => simp [layer,LiveAt,fullValue]
  | succ n ih =>
    rw [layer,conv]
    refine (ae_map_iff mult_cont.measurable.aemeasurable
      (measurableSet_lt measurable_const measurable_subtypeVal)).mpr ?_
    exact ((Measure.quasiMeasurePreserving_fst.ae ih).and
      (Measure.quasiMeasurePreserving_snd.ae hp)).mono fun _ hz => mul_pos hz.1 hz.2

structure Character (f : UnitInterval → ℝ) : Prop where
  cont : Continuous f
  one : f fullValue = 1
  factor : ∀ a b, f (mult a b) = f a*f b

theorem rad_char (n : ℕ) : Character (rad n) :=
  ⟨by unfold rad; fun_prop,by simp [rad,fullValue],fun a b => by
    simp only [rad,mult,sqrt_mul a.property.1,mul_pow]; ring⟩

theorem pow_char (n : ℕ) : Character (powAt n) :=
  ⟨by unfold powAt; fun_prop,by simp [powAt,fullValue],fun a b => mul_pow _ _ _⟩

variable {P Q : Scalar} [IsFiniteMeasure P] [IsFiniteMeasure Q] {f : UnitInterval → ℝ}

theorem Character.product (h : Character f) :
    (∫ x, f x ∂conv P Q) = (∫ x, f x ∂P)*(∫ x, f x ∂Q) := by
  rw [conv,integral_map mult_cont.measurable.aemeasurable h.cont.aestronglyMeasurable]
  simp only [Function.uncurry,h.factor]
  exact integral_prod_mul _ _

theorem Character.pow (h : Character f) (n : ℕ) :
    (∫ x, f x ∂layer P n) = (∫ x, f x ∂P)^n := by
  induction n with
  | zero => simp [layer,h.one]
  | succ n ih => rw [layer,h.product,ih,pow_succ]

theorem layer_mass (P : Scalar) [IsFiniteMeasure P] (n : ℕ) :
    (layer P n).real Set.univ = (P.real Set.univ)^n := by
  simpa [powAt] using (pow_char 0).pow (P := P) n
end Response.SAT.Frame
