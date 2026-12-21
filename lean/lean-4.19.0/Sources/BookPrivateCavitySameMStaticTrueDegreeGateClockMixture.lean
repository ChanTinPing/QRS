module

public import BookPrivateCavitySameMStaticTrueDegreeGateTapeProduct
@[expose] public section

namespace JSP960.BookPrivateCavity
open MeasureTheory Set
open scoped ENNReal BigOperators
noncomputable section

def degreeGateZeroClock (a : ℝ≥0∞) : Measure ℝ :=
  a • Measure.dirac 0 + (1-a) • clockMeasure

instance degreeGateZeroClock_probability (a : ℝ≥0∞) [h : Fact (a≤1)] :
    IsProbabilityMeasure (degreeGateZeroClock a) := by
  constructor
  rw [degreeGateZeroClock,Measure.add_apply,Measure.smul_apply,Measure.smul_apply]
  simp [tsub_add_cancel_of_le h.out,add_comm a]

theorem degree_gate_zero_clock_atom (a : ℝ≥0∞) :
    degreeGateZeroClock a {0}=a := by
  simp [degreeGateZeroClock,Measure.add_apply,Measure.smul_apply,clockMeasure,
    Measure.restrict_apply,show ({0}:Set ℝ)∩Ioc 0 1=∅ from by ext x; simp; aesop]

theorem degree_gate_zero_clock_regular (a : ℝ≥0∞) (t : ℝ) (F : ℝ→ℝ≥0∞) :
    (∫⁻ x in Ioc (0:ℝ) t,F x ∂degreeGateZeroClock a) =
      (1-a) * ∫⁻ x in Ioc (0:ℝ) t,F x ∂clockMeasure := by
  have h0 : (0:ℝ)∉Ioc (0:ℝ) t := by simp
  rw [degreeGateZeroClock,Measure.restrict_add,lintegral_add_measure,
    setLIntegral_smul_measure,setLIntegral_smul_measure,restrict_dirac]
  simp [h0]

def degreeGateFixedTypeClock {T : Type*} [DecidableEq T] (τ : T) (a : ℝ≥0∞) (t : T) : Measure ℝ :=
  degreeGateZeroClock (if t=τ then a else 0)

instance degreeGateFixedTypeClock_probability {T : Type*} [DecidableEq T] (τ : T)
    (a : ℝ≥0∞) [h : Fact (a≤1)] (t : T) :
    IsProbabilityMeasure (degreeGateFixedTypeClock τ a t) := by
  letI : Fact ((if t=τ then a else 0)≤1) := ⟨by split_ifs <;> simp_all [h.out]⟩
  unfold degreeGateFixedTypeClock
  infer_instance

theorem degree_gate_gated_branch_regular_factor {E T : Type} [DecidableEq T]
    (C : Catalog (E := E) (T := T)) (τ : T) (a : ℝ≥0∞) [h : Fact (a≤1)]
    (n : ℕ) (e : E) (q : T) (t : ℝ) :
    let μ := degreeGateFixedTypeClock τ a
    let b := if q=τ then a else 0
    let I := ∫⁻ x in Ioc 0 t,
      C.gatedTapeLaw μ n (C.left e q) (some q)
        (Prod.mk x ⁻¹' C.gatedChild n (C.left e q) q) *
      C.gatedTapeLaw μ n (C.right e q) (some q)
        (Prod.mk x ⁻¹' C.gatedChild n (C.right e q) q) ∂clockMeasure
    1-C.gatedBranchLaw μ n e q (C.gatedHit n e q t)=(1-b)*(1-I) := by
  intro μ b I
  rw [gated_branch_exact]
  change 1-(degreeGateZeroClock b {0}+ (∫⁻ x in Ioc 0 t, _ ∂degreeGateZeroClock b)) = _
  rw [degree_gate_zero_clock_atom,degree_gate_zero_clock_regular,tsub_add_eq_tsub_tsub,ENNReal.mul_sub,mul_one]
  intro _ _
  exact ne_top_of_le_ne_top ENNReal.one_ne_top (tsub_le_self : 1-b≤1)
end
end JSP960.BookPrivateCavity
