module

public import SATEnergyJensenPhysicalArms
public import SATEnergyLeafMobius
public import Response.SATModel.Boundary
@[expose] public section

/-! Squared transport of the two real fractional responses at a marked
true child. The other child has the stationary prior; the two unmarked
arms are independent Poisson products. -/
noncomputable section
open scoped BigOperators
open MeasureTheory Finset Set Response.ER Response.SAT
namespace Response.SATModel.EnergyBridge
open LeafMobius

def slopeSiblingLaw (ρ : Law) (d : ℝ) : Measure (UnitInterval×(UnitInterval×UnitInterval)) :=
  ρ.toMeasure.prod (independent (armPrior d ρ) (armPrior d ρ))

instance (ρ : Law) (d : ℝ) : IsProbabilityMeasure (slopeSiblingLaw ρ d) := by
  unfold slopeSiblingLaw independent
  infer_instance

def slopePairAt (z : UnitInterval×(UnitInterval×UnitInterval)) : LeafMobius×LeafMobius :=
  let U := fieldU z.2.1.val z.2.2.val
  let V := fieldV z.2.1.val z.2.2.val
  let C := fieldC z.2.1.val z.2.2.val
  (LeafMobius.positiveSign U V C z.1.val, LeafMobius.negativeSign V z.1.val)

def actualSquaredPathStep (ρ : Law) (d : ℝ) (H : ℝ → ℝ) (x : ℝ) : ℝ :=
  2*d*(∫ z, (slopePairAt z).1.slope x^2*H ((slopePairAt z).1.eval x)+
    (slopePairAt z).2.slope x^2*H ((slopePairAt z).2.eval x) ∂slopeSiblingLaw ρ d)

def witnessWeight (x : ℝ) : ℝ := (1-x)⁻¹

def actualRelativeRead (x : ℝ) (z : UnitInterval×(UnitInterval×UnitInterval)) : ℝ :=
  z.1.val^2/(1-x*z.1.val)*actualSquaredBracket (x*z.1.val) z.2

theorem actual_relative_pointwise {x : ℝ} (hx : x∈Set.Ico 0 1)
    (z : UnitInterval×(UnitInterval×UnitInterval))
    (ha : 0<z.2.1.val) (hd : 0<z.2.2.val) :
    (1-x)*((slopePairAt z).1.slope x^2*witnessWeight ((slopePairAt z).1.eval x)+
      (slopePairAt z).2.slope x^2*witnessWeight ((slopePairAt z).2.eval x)) =
      (1-x)*actualRelativeRead x z := by
  let A := z.2.1.val
  let D := z.2.2.val
  let U := fieldU A D
  let V := fieldV A D
  let C := fieldC A D
  let b := z.1.val
  have hA : A∈Set.Ioc 0 1 := ⟨ha,z.2.1.property.2⟩
  have hD : D∈Set.Ioc 0 1 := ⟨hd,z.2.2.property.2⟩
  have hW := physical_fieldW_pos hA hD
  have hUC : C=1-U-V := by
    unfold U V C fieldU fieldV fieldC
    field_simp [hW.ne']
    unfold fieldW
    ring
  have hU : U∈Set.Ico 0 1 := physical_fieldU_range hA hD
  have hV : V∈Set.Ico 0 1 := by
    have h : fieldU D A=V := by unfold V fieldU fieldV fieldW; congr 1; ring
    exact h ▸ physical_fieldU_range hD hA
  have ht : x*b∈Set.Ico 0 1 :=
    ⟨mul_nonneg hx.1 z.1.property.1,(mul_le_of_le_one_right hx.1 z.1.property.2).trans_lt hx.2⟩
  have hxt : 1-x*b≠0 := (sub_pos.mpr ht.2).ne'
  have hxtV : 1-x*b*V≠0 := (sub_pos.mpr
    ((mul_le_of_le_one_right ht.1 hV.2.le).trans_lt ht.2)).ne'
  have h := pairedDerivative_algebra hU.2.ne hV.2.ne hxt hxtV hUC (actualField_sub_U_rational hA hD)
  change (1-x)*((LeafMobius.positiveSign U V C b).slope x^2*witnessWeight
      ((LeafMobius.positiveSign U V C b).eval x)+
      (LeafMobius.negativeSign V b).slope x^2*witnessWeight
      ((LeafMobius.negativeSign V b).eval x))=(1-x)*actualRelativeRead x z
  rw [LeafMobius.positiveSign_eval,LeafMobius.negativeSign_eval,
    LeafMobius.positiveSign_slope _ _ _ _ _ hUC,LeafMobius.negativeSign_slope]
  unfold witnessWeight
  simp only [div_eq_mul_inv] at h
  simp only [div_eq_mul_inv]
  refine h.trans ?_
  unfold actualRelativeRead actualSquaredBracket ordinaryDerivativeRead cubeDerivativeRead
  simp only [actualArmScalar_value,div_eq_mul_inv]
  change (1-x)*b^2*(1-x*b)⁻¹*(V*(1-V)*((1-x*b*V)^2)⁻¹+
    A*((1-V)*(1-x*b*V)⁻¹)^3) = _
  ring

theorem actual_relative_step_eq (ρ : Law) (d : ℝ) {x : ℝ} (hx : x∈Set.Ico 0 1)
    (hρ : Regular ρ) :
    (1-x)*actualSquaredPathStep ρ d witnessWeight x =
      (2*d)*(1-x)*(∫ z,actualRelativeRead x z ∂slopeSiblingLaw ρ d) := by
  let A := armPrior d ρ
  have hA := positive_arm_of_regular ρ d hρ.1
  have hB : ∀ᵐ z ∂independent A A,0<z.1.val ∧ 0<z.2.val := by
    unfold independent
    exact (Measure.quasiMeasurePreserving_fst.ae hA).and (Measure.quasiMeasurePreserving_snd.ae hA)
  have he := (Measure.quasiMeasurePreserving_snd (μ:=ρ.toMeasure) (ν:=independent A A)).ae hB
  unfold actualSquaredPathStep
  rw [mul_left_comm (1-x),mul_assoc (2*d) (1-x),← integral_const_mul (1-x),← integral_const_mul (1-x)]
  apply congrArg (fun r : ℝ => 2*d*r)
  refine integral_congr_ae ?_
  filter_upwards [he] with z hz
  exact actual_relative_pointwise hx z hz.1 hz.2

#print axioms actual_relative_pointwise
#print axioms actual_relative_step_eq
end Response.SATModel.EnergyBridge