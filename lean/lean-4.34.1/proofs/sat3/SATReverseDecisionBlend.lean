module

public import SATReverseLiftValue
@[expose] public section

/-! XXVI (9): scored experiments for product moments. -/
noncomputable section
open scoped Classical ENNReal Topology ProbabilityTheory
open MeasureTheory ProbabilityTheory Filter Set Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport.Cavity
open ER

variable {A B : Type} [MeasurableSpace A] [MeasurableSpace B]

def blend (x : UnitInterval) (f : Bool → ℝ) := x.val*f true + (1-x.val)*f false

def pairBlend (x y : UnitInterval) (f : Bool → Bool → ℝ) :=
  blend x (fun i=>blend y (f i))

theorem blend_abs (x : UnitInterval) {f : Bool → ℝ} {c : ℝ} (hf : ∀ i,|f i|≤c) :
    |blend x f| ≤ c := by
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg x.property.1,abs_of_nonneg (sub_nonneg.mpr x.property.2)]
  exact (add_le_add (mul_le_mul_of_nonneg_left (hf true) x.property.1)
    (mul_le_mul_of_nonneg_left (hf false) (sub_nonneg.mpr x.property.2))).trans_eq (by ring)

theorem blend_gap (x y : UnitInterval) {f : Bool → ℝ} {c : ℝ} (hf : ∀ i,|f i|≤c) :
    |blend x f-blend y f| ≤ 2*c*|x.val-y.val| := by
  rw [show blend x f-blend y f = (f true-f false)*(x.val-y.val) by unfold blend;ring,
    abs_mul]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  rw [two_mul]
  exact (abs_sub _ _).trans (add_le_add (hf true) (hf false))

theorem pairBlend_gap (x y x' y' : UnitInterval) {f : Bool → Bool → ℝ} {c : ℝ}
    (hf : ∀ i j, |f i j|≤c) :
    |pairBlend x y f - pairBlend x' y' f| ≤ 2*c*(|x.val-x'.val|+|y.val-y'.val|) := by
  rw [mul_add]
  refine (abs_sub_le _ (pairBlend x' y f) _).trans (add_le_add
    (blend_gap x x' (f:=fun i=>blend y (f i)) (fun i=>blend_abs y (hf i))) ?_)
  have he : pairBlend x' y f - pairBlend x' y' f =
      blend x' (fun i=>blend y (f i)-blend y' (f i)) := by
    simp only [pairBlend,blend]; ring
  rw [he]
  exact blend_abs x' (fun i=>blend_gap y y' (hf i))

theorem soup_int (x : UnitInterval) (R : Bool → ProbabilityMeasure A)
    {f : A → ℝ} (hf : ∀ b, Integrable f (R b : Measure A)) :
    (∫ a,f a ∂soup x R) = blend x (fun b=>∫ a,f a ∂(R b : Measure A)) := by
  rw [soup,integral_add_measure ((hf true).smul_measure ENNReal.ofReal_ne_top)
    ((hf false).smul_measure ENNReal.ofReal_ne_top),integral_smul_measure,integral_smul_measure,
    ENNReal.toReal_ofReal x.property.1,ENNReal.toReal_ofReal (sub_nonneg.mpr x.property.2)]
  rfl

theorem selected_int (x : UnitInterval) (R : Bool → ProbabilityMeasure A)
    (f : A → ℝ) :
    (∫ a,f a ∂selected x R) = x.val*(∫ a,f a ∂(R true : Measure A)) := by
  rw [selected,integral_smul_measure,ENNReal.toReal_ofReal x.property.1]
  rfl

theorem duo_int (x y : UnitInterval) (R : Bool → ProbabilityMeasure A)
    (S : Bool → ProbabilityMeasure B) {f : A × B → ℝ}
    (hf : ∀ i j, Integrable f ((R i : Measure A).prod (S j : Measure B))) :
    (∫ p,f p ∂(soup x R).prod (soup y S)) =
      pairBlend x y (fun i j=>∫ p,f p ∂(R i : Measure A).prod (S j : Measure B)) := by
  have h (i : Bool) : Integrable f ((R i : Measure A).prod (soup y S)) := by
    rw [soup,Measure.prod_add,Measure.prod_smul_right,Measure.prod_smul_right]
    exact ((hf i true).smul_measure ENNReal.ofReal_ne_top).add_measure
      ((hf i false).smul_measure ENNReal.ofReal_ne_top)
  have he (i : Bool) : (∫ p,f p ∂(R i : Measure A).prod (soup y S)) =
      blend y (fun j=>∫ p,f p ∂(R i : Measure A).prod (S j : Measure B)) := by
    rw [soup,Measure.prod_add,Measure.prod_smul_right,Measure.prod_smul_right,
      integral_add_measure ((hf i true).smul_measure ENNReal.ofReal_ne_top)
        ((hf i false).smul_measure ENNReal.ofReal_ne_top),integral_smul_measure,integral_smul_measure,
      ENNReal.toReal_ofReal y.property.1,ENNReal.toReal_ofReal (sub_nonneg.mpr y.property.2)]
    rfl
  let _ := soup_prob y S
  rw [soup,Measure.add_prod,Measure.prod_smul_left,Measure.prod_smul_left,
    integral_add_measure ((h true).smul_measure ENNReal.ofReal_ne_top)
      ((h false).smul_measure ENNReal.ofReal_ne_top),integral_smul_measure,integral_smul_measure,
    ENNReal.toReal_ofReal x.property.1,ENNReal.toReal_ofReal (sub_nonneg.mpr x.property.2),he,he]
  rfl

#print axioms pairBlend_gap
#print axioms duo_int
end Response.SATModel.ReverseReport.Cavity
