module

public import ERReportPush
public import Response.ER.ProbeLaw
public import Mathlib.MeasureTheory.Integral.Pi
@[expose] public section

open Filter MeasureTheory Finset Response.ER Response.ER.Probe
open scoped Classical ENNReal Topology BoundedContinuousFunction
noncomputable section

namespace Response.ERLower.ReportFixed

variable {A J : Type} [Fintype A] [Fintype J] [DecidableEq J]

abbrev OtherPorts (i : J) := {j : J // j ≠ i}

def reportWord (p : Probe.Law A) (rev : A → A) (word : J → A) (i : J)
    (rows : OtherPorts i → Posterior A) :=
  ∏ j : OtherPorts i, (rows j).val (rev (word j.val)) / p.w (word j.val)

theorem reportWord_nonneg (p : Probe.Law A) (rev : A → A) (word : J → A) (i : J)
    (rows : OtherPorts i → Posterior A) : 0 ≤ reportWord p rev word i rows :=
  Finset.prod_nonneg (fun j _ => div_nonneg ((rows j).property.1 _) (p.nonneg _))

def factoryRaw (p : Probe.Law A) (rev : A → A) (π : Probe.Law (J → A)) (i : J) :
    C((OtherPorts i → Posterior A),A → ℝ) :=
  ⟨fun rows a => ∑ word : J → A, (if word i = a then π.w word else 0) *
    reportWord p rev word i rows,
    continuous_pi (fun _a => continuous_finsetSum _ (fun word _ => continuous_const.mul
      (continuous_finsetProd _ (fun j _ => ((continuous_apply (rev (word j.val))).comp
        (continuous_subtypeVal.comp (continuous_apply j))).div_const _))))⟩

theorem factoryRaw_nonneg (p : Probe.Law A) (rev : A → A) (π : Probe.Law (J → A))
    (i : J) (rows : OtherPorts i → Posterior A) (a : A) :
    0 ≤ factoryRaw p rev π i rows a := by
  apply Finset.sum_nonneg
  intro word _
  apply mul_nonneg _ (reportWord_nonneg p rev word i rows)
  split <;> first | exact π.nonneg word | exact le_rfl

def Calibrated (Γ : Channel A) (p : Probe.Law A) : Prop :=
  ∀ a, (∫ x, x.val a ∂(Γ : Measure (Posterior A))) = p.w a

theorem reportWord_read (Γ : Channel A) (p : Probe.Law A) (cal : Calibrated Γ p)
    (rev : A → A) (sym : ∀ a, p.w (rev a) = p.w a) (hp : ∀ a, 0 < p.w a)
    (word : J → A) (i : J) :
    (∫ x, reportWord p rev word i x
      ∂(ProbabilityMeasure.pi (fun _ : OtherPorts i => Γ)).toMeasure) = 1 := by
  change (∫ x, (∏ j : OtherPorts i, (x j).val (rev (word j.val)) / p.w (word j.val))
    ∂Measure.pi (fun _ : OtherPorts i => Γ.toMeasure)) = 1
  rw [integral_fintype_prod_eq_prod (fun (j : OtherPorts i) (x : Posterior A) =>
    x.val (rev (word j.val)) / p.w (word j.val)) (μ := fun _ => Γ.toMeasure)]
  apply Finset.prod_eq_one
  intro j _
  rw [integral_div, cal, sym, div_self (hp _).ne']

theorem factoryRaw_read (Γ : Channel A) (p : Probe.Law A) (cal : Calibrated Γ p)
    (rev : A → A) (sym : ∀ a, p.w (rev a) = p.w a) (hp : ∀ a, 0 < p.w a)
    (π : Probe.Law (J → A)) (i : J) (a : A) :
    (∫ x, factoryRaw p rev π i x a
      ∂(ProbabilityMeasure.pi (fun _ : OtherPorts i => Γ)).toMeasure) =
      ∑ word : J → A, if word i = a then π.w word else 0 := by
  change (∫ x, (∑ word : J → A, (if word i = a then π.w word else 0) *
    reportWord p rev word i x)
    ∂(ProbabilityMeasure.pi (fun _ : OtherPorts i => Γ)).toMeasure) = _
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro word _
    rw [integral_const_mul, reportWord_read Γ p cal rev sym hp, mul_one]
  · intro word _
    apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    exact continuous_const.mul (continuous_finsetProd _ (fun j _ =>
      ((continuous_apply (rev (word j.val))).comp
        (continuous_subtypeVal.comp (continuous_apply j))).div_const _))

theorem clippedCoord_posterior_massTest {X : Type} (raw : X → A → ℝ)
    (hn : ∀ x a, 0 ≤ raw x a) (fallback : Posterior A) (x : X) (a : A) :
    massTest raw (clippedCoord a) x = raw x a := by
  by_cases h : starMass raw x = 0
  · have h0 : raw x a ≤ 0 :=
      (Finset.single_le_sum (f := raw x) (fun b _ => hn x b) (Finset.mem_univ a)).trans_eq h
    change starMass raw x * _ = _
    rw [h, zero_mul]
    exact (le_antisymm h0 (hn x a)).symm
  · have hEq : (fun b => raw x b / starMass raw x) = (posterior raw hn fallback x).val := by
      funext b
      rw [posterior_apply, ite_eq_right h]
    change starMass raw x * clippedCoord a (fun b => raw x b / starMass raw x) = _
    rw [hEq, clippedCoord_on_simplex]
    change starMass raw x * (posterior raw hn fallback x).val a = _
    rw [posterior_apply, ite_eq_right h]
    exact mul_div_cancel₀ _ h

theorem factoryStarPush_coordinate (Γ : Channel A) (p : Probe.Law A) (cal : Calibrated Γ p)
    (rev : A → A) (sym : ∀ a, p.w (rev a) = p.w a) (hp : ∀ a, 0 < p.w a)
    (π : Probe.Law (J → A)) (i : J) (fallback : Posterior A) (a : A) :
    (∫ x, x.val a ∂starPush Γ (factoryRaw p rev π i) (factoryRaw_nonneg p rev π i) fallback) =
      ∑ word : J → A, if word i = a then π.w word else 0 := by
  have h := starPush_read Γ (factoryRaw p rev π i)
    (factoryRaw_nonneg p rev π i) fallback (clippedCoord a)
  simp_rw [clippedCoord_on_simplex,
    clippedCoord_posterior_massTest (factoryRaw p rev π i)
      (factoryRaw_nonneg p rev π i) fallback] at h
  exact h.trans (factoryRaw_read Γ p cal rev sym hp π i a)

end Response.ERLower.ReportFixed

#print axioms Response.ERLower.ReportFixed.factoryRaw_read
#print axioms Response.ERLower.ReportFixed.factoryStarPush_coordinate
