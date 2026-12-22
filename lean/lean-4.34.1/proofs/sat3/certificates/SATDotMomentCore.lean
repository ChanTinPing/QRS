module

public import Response.SAT.Batch
public import Response.SAT.Inverse
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
@[expose] public section

/-! The calibrated decomposition of the actual SAT kappa price and the
final integration step of its independent finite dual certificate. -/
noncomputable section
namespace Response.SATSign.DotMoment
open MeasureTheory Real
open Response.ER (UnitInterval Law)
open Response.SAT

/- Literally the two physical formulas in Response.SAT.GBits, without
   its interval arithmetic. The old constants are definitionally equal. -/
def physicalDust (x : Input) := (√x.2.val - x.2.val)/√x.1.val
def physicalKappa (d : ℝ) (ν : ChannelLaw) :=
  2*d*(∫ x, physicalDust x ∂(Reflection.hit ν ν).toMeasure)

theorem physical_root_gap (x : UnitInterval) : 0 ≤ √x.val - x.val := by
  nlinarith only [sqrt_nonneg x.val,sq_sqrt x.property.1,
    sqrt_le_one.mpr x.property.2,
    mul_le_of_le_one_left (sqrt_nonneg x.val) (sqrt_le_one.mpr x.property.2)]

/-- The ordinary one-arm calibration also holds for measurable readouts,
not just for the continuous tests used to define calibrated laws. -/
theorem physical_weighted_projection {ρ : Law} {Γ : ChannelLaw} (h : Calibrated ρ Γ)
    {g : UnitInterval→ℝ} (hg : Measurable g) :
    (∫ u:Input,u.2.val*g u.1 ∂Γ.toMeasure)=(∫ u:UnitInterval,u.val*g u ∂ρ.toMeasure) := by
  have hF : Measurable (fun u:Input=>u.2.val) := measurable_subtypeVal.comp measurable_snd
  have hS : Measurable (fun u:UnitInterval=>u.val) := measurable_subtypeVal
  have inst₁ : IsFiniteMeasure (byWeight Γ.toMeasure (fun u:Input=>u.2.val)) :=
    isFiniteMeasure_withDensity_ofReal (compact_int (continuous_subtypeVal.comp continuous_snd)).2
  have inst₂ : IsFiniteMeasure (byWeight ρ.toMeasure (fun u:UnitInterval=>u.val)) :=
    isFiniteMeasure_withDensity_ofReal (compact_int continuous_subtypeVal).2
  have hLaw : (byWeight Γ.toMeasure (fun u:Input=>u.2.val)).map Prod.fst=
      byWeight ρ.toMeasure (fun u:UnitInterval=>u.val) := by
    apply Measure.ext_of_integral_eq_on_compactlySupported
    intro f
    have hf : Continuous (fun u : UnitInterval=>f u) := f.continuous
    rw [integral_map_of_stronglyMeasurable measurable_fst hf.stronglyMeasurable,
      weighted _ hF (fun u=>u.2.property.1),weighted _ hS (fun u=>u.property.1)]
    exact (h _ f.continuous).2
  have hgLaw := congrArg (fun L : Measure UnitInterval => ∫ u,g u ∂L) hLaw
  rw [integral_map_of_stronglyMeasurable measurable_fst hg.stronglyMeasurable,
      weighted _ hF (fun u=>u.2.property.1),weighted _ hS (fun u=>u.property.1)] at hgLaw
  exact hgLaw



def sourceLaw (ρ : Law) : Law := pushScalar avoid_cont ρ ρ

def pairLaw (ν : ChannelLaw) : ChannelLaw := Reflection.hit ν ν

def rootPrice (u : UnitInterval) : ℝ := (2 * √u.val)⁻¹

def priorHalf (ρ : Law) : ℝ :=
  ∫ u, (1-u.val) * rootPrice u ∂(sourceLaw ρ).toMeasure

def gramDiagonal (ν : ChannelLaw) : ℝ :=
  ∫ u, (1-√u.2.val)^2 * rootPrice u.1 ∂(pairLaw ν).toMeasure

theorem root_meas : Measurable rootPrice := by
  unfold rootPrice
  fun_prop

theorem root_nonneg (u : UnitInterval) : 0 ≤ rootPrice u := by
  unfold rootPrice
  positivity

theorem root_le (u : UnitInterval) : rootPrice u ≤ reciprocal u := by
  unfold rootPrice reciprocal
  by_cases hx : u.val = 0
  · simp [hx]
  have hu : 0 < u.val := lt_of_le_of_ne u.property.1 (Ne.symm hx)
  apply inv_anti₀ hu
  linarith only [physical_root_gap u, sqrt_nonneg u.val]

theorem root_integrable {ρ : Law} (hr : Regular ρ) :
    Integrable rootPrice (sourceLaw ρ).toMeasure := by
  unfold sourceLaw
  apply hr.avoid_safe.2.mono' root_meas.aestronglyMeasurable
  filter_upwards with u
  rw [Real.norm_eq_abs, abs_of_nonneg (root_nonneg u)]
  exact root_le u

theorem root_weighted {α : Type} [MeasurableSpace α]
    {μ : Measure α} {r f : α → ℝ} (hi : Integrable r μ) (hf : Measurable f)
    (h : ∀ x, f x ∈ Set.Icc (0:ℝ) 1) :
    Integrable (fun x => f x * r x) μ :=
  hi.bdd_mul hf.aestronglyMeasurable (c := 1)
    (.of_forall fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (h x).1]; exact (h x).2)

theorem dust_identity (u : Input) :
    physicalDust u = (1-u.2.val)*rootPrice u.1 - (1-√u.2.val)^2*rootPrice u.1 := by
  rw [physicalDust,rootPrice, ← sub_mul, div_eq_mul_inv, mul_inv]
  have h : (1-u.2.val)-(1-√u.2.val)^2 = 2*(√u.2.val-u.2.val) := by
    nlinarith only [sq_sqrt u.2.property.1]
  rw [h]
  ring

theorem actual_kappa_identity {ρ : Law} {ν : ChannelLaw} {d : ℝ}
    (hr : Regular ρ) (hcal : Calibrated ρ ν) :
    physicalKappa d ν = 2*d*(priorHalf ρ - gramDiagonal ν) := by
  let C := pairLaw ν
  let Q := sourceLaw ρ
  have hcal' : Calibrated Q C := hcal.push hcal avoid_cont avoid_affine
  have hQ : Integrable rootPrice Q.toMeasure := root_integrable hr
  have hC : Integrable (fun u : Input => rootPrice u.1) C.toMeasure := by
    apply (integrable_map_measure root_meas.aestronglyMeasurable measurable_fst.aemeasurable).mp
    rwa [hcal'.fst]
  have h₁ := root_weighted hC (f := fun u : Input => 1-u.2.val) (by fun_prop)
    (fun u => ⟨sub_nonneg.mpr u.2.property.2, sub_le_self _ u.2.property.1⟩)
  have h₂ := root_weighted hC (f := fun u : Input => (1-√u.2.val)^2) (by fun_prop)
    (fun u => ⟨sq_nonneg _, pow_le_one₀ (sub_nonneg.mpr (sqrt_le_one.mpr u.2.property.2))
      (sub_le_self _ (sqrt_nonneg _))⟩)
  have he : (∫ u : Input,(1-u.2.val)*rootPrice u.1 ∂C.toMeasure) = priorHalf ρ := by
    unfold priorHalf
    change _ = ∫ u, (1-u.val)*rootPrice u ∂Q.toMeasure
    simp only [sub_mul,one_mul]
    rw [integral_sub hC
      (root_weighted hC (f := fun u : Input => u.2.val) (by fun_prop) (fun u => u.2.property))]
    rw [integral_sub hQ
      (root_weighted hQ (f := fun u : UnitInterval => u.val) (by fun_prop) (fun u => u.property))]
    rw [physical_weighted_projection hcal' root_meas]
    congr 1
    rw [← hcal'.fst, integral_map measurable_fst.aemeasurable root_meas.aestronglyMeasurable]
  unfold physicalKappa gramDiagonal
  change 2*d*(∫ u, physicalDust u ∂C.toMeasure) = 2*d*(priorHalf ρ - _)
  congr 1
  simp_rw [dust_identity]
  rw [integral_sub h₁ h₂,he]

/-- Cancel a bounded Borel slope on the original physical report. -/
theorem weighted_cancel {ρ : Law} {ν : ChannelLaw} (hcal : Calibrated ρ ν)
    {ℓ : UnitInterval → ℝ} (hm : Measurable ℓ) {L : ℝ} (hb : ∀ x, |ℓ x| ≤ L) :
    Integrable (fun u : Input => (u.2.val-u.1.val)*ℓ u.1) ν.toMeasure ∧
    (∫ u : Input, (u.2.val-u.1.val)*ℓ u.1 ∂ν.toMeasure) = 0 := by
  have hQ : Integrable ℓ ρ.toMeasure := (integrable_const (μ := ρ.toMeasure) L).mono'
    hm.aestronglyMeasurable (.of_forall hb)
  have hC : Integrable (fun u : Input => ℓ u.1) ν.toMeasure := by
    apply (integrable_map_measure hm.aestronglyMeasurable measurable_fst.aemeasurable).mp
    rwa [hcal.fst]
  have hp := root_weighted hC (f := fun u : Input => u.2.val) (by fun_prop) (fun u => u.2.property)
  have hx := root_weighted hC (f := fun u : Input => u.1.val) (by fun_prop) (fun u => u.1.property)
  simp_rw [sub_mul]
  refine ⟨hp.sub hx, ?_⟩
  rw [integral_sub hp hx, sub_eq_zero, physical_weighted_projection hcal hm,
    ← hcal.fst, integral_map measurable_fst.aemeasurable]
  exact (show Measurable (fun x : UnitInterval => x.val*ℓ x) from measurable_subtypeVal.mul hm).aestronglyMeasurable

theorem actual_cap_of_dual {ρ : Law} {ν : ChannelLaw} {d b V T K ε : ℝ}
    {D ℓ : UnitInterval → ℝ} {cross : Input → ℝ} {s : ℕ} {L : ℝ}
    (hr : Regular ρ) (hcal : Calibrated ρ ν)
    (hd : 0 < d) (hb : 0 ≤ b) (hκ : K ≤ physicalKappa d ν)
    (hV : priorHalf ρ ≤ V)
    (hG : 2*(∫ u, cross u ∂ν.toMeasure) ≤ gramDiagonal ν+T)
    (hcross : Integrable cross ν.toMeasure)
    (hD : Continuous D) (hℓ : Measurable ℓ) (hl : ∀ x, |ℓ x| ≤ L)
    (hbox : ∀ u : Input, u.2.val^s - 2*b*cross u ≤ D u.1+(u.2.val-u.1.val)*ℓ u.1+ε) :
    mixed ν s 0 ≤ (∫ x, D x ∂ρ.toMeasure)+ε + b*(V+T-K/(2*d)) := by
  have hpow : Integrable (fun u : Input => u.2.val^s) ν.toMeasure := compact_int (by fun_prop)
  have hD' : Integrable (fun u : Input => D u.1) ν.toMeasure :=
    compact_int (hD.comp continuous_fst)
  obtain ⟨hj,hj0⟩ := weighted_cancel hcal hℓ hl
  have hi := integral_mono (hpow.sub (hcross.const_mul (2*b)))
      ((hD'.add hj).add (integrable_const ε)) hbox
  simp only [Pi.sub_apply,Pi.add_apply] at hi
  have hsum : Integrable (fun u : Input => D u.1+(u.2.val-u.1.val)*ℓ u.1) ν.toMeasure :=
    hD'.add hj
  rw [integral_sub hpow (hcross.const_mul _), integral_const_mul,
    integral_add hsum (integrable_const ε), integral_add hD' hj,
    hj0, integral_const,probReal_univ,one_smul,add_zero,(hcal D hD).1] at hi
  have he : (∫ u : Input, u.2.val^s ∂ν.toMeasure) = mixed ν s 0 := by
    simp [mixed,mono]
  rw [he] at hi
  have hh : K/(2*d) ≤ priorHalf ρ-gramDiagonal ν := by
    rw [div_le_iff₀ (by positivity)]
    simpa only [actual_kappa_identity hr hcal,mul_comm (priorHalf ρ - gramDiagonal ν)] using hκ
  nlinarith only [hi, mul_le_mul_of_nonneg_left hG hb,
    mul_le_mul_of_nonneg_left hV hb,mul_le_mul_of_nonneg_left hh hb]

#print axioms actual_kappa_identity
#print axioms weighted_cancel
#print axioms actual_cap_of_dual
end Response.SATSign.DotMoment
