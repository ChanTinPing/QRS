module

public import ERReportWindow
public import ERShorter
@[expose] public section

/-! Instantiate the same measured update with the finite factory's
macro star-word law and its physical socket marginal. -/

open scoped BigOperators Classical ENNReal Topology BoundedContinuousFunction
open MeasureTheory Finset Filter
open Response.ER Response.ER.Probe Response.ERLower.Macro
noncomputable section
namespace Response.ERLower.ReportFixed

variable {A : Type} [Fintype A] {d : ℝ} {l k : ℕ}

abbrev FactoryPort (l : ℕ) := Σ j : Z l, Fin (j.val + 1)

def socketWeight (hd : 0 < d) (t : FactoryPort l) : ℝ :=
  (tag hd l).w t.1 / ((t.1.val : ℝ) + 1)

theorem socketWeight_nonneg (hd : 0 < d) (t : FactoryPort l) :
    0 ≤ socketWeight hd t := div_nonneg ((tag hd l).nonneg _) (by positivity)

theorem socketWeight_total (hd : 0 < d) :
    (∑ t : FactoryPort l, socketWeight hd t) = 1 := by
  rw [Fintype.sum_sigma]
  simp only [socketWeight, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one]
  calc
    _ = ∑ j : Z l, (tag hd l).w j := by
      apply Finset.sum_congr rfl
      intro j _
      have h : ((j.val : ℝ) + 1) ≠ 0 := by positivity
      field_simp
    _ = 1 := (tag hd l).total

def tagWord (π : Stars l A k) (j : Z l) : Probe.Law (Fin (j.val + 1) → A) :=
  Response.SATGraph.push (π j) (fun w i => (w i).tag)

def macroRaw (hd : 0 < d) (π : Stars l A k) (rev : A → A) (t : FactoryPort l) :
    C(OtherPorts t.2 → Posterior A, A → ℝ) :=
  factoryRaw (marginal hd π) rev (tagWord π t.1) t.2

theorem macroRaw_nonneg (hd : 0 < d) (π : Stars l A k) (rev : A → A) (t : FactoryPort l) :
    ∀ q a, 0 ≤ macroRaw hd π rev t q a :=
  factoryRaw_nonneg _ _ _ _

def macroUpdate (hd : 0 < d) (π : Stars l A k) (rev : A → A)
    (fallback : Posterior A) (Γ : Channel A) : Measure (Posterior A) :=
  updateMeasure (socketWeight hd) (macroRaw hd π rev) (macroRaw_nonneg hd π rev) fallback Γ

theorem tagWord_coordinate (π : Stars l A k) (t : FactoryPort l) (a : A) :
    (∑ w : Fin (t.1.val + 1) → A, if w t.2 = a then (tagWord π t.1).w w else 0) =
      avg (π t.1) (fun w => if (w t.2).tag = a then 1 else 0) := by
  calc
    _ = avg (tagWord π t.1) (fun w => if w t.2 = a then 1 else 0) := by
      exact Finset.sum_congr rfl (fun w _ => by split <;> simp_all)
    _ = _ := Response.SATGraph.avg_push _ _ _

theorem macroUpdate_coordinate (hd : 0 < d) (π : Stars l A k) (rev : A → A)
    (fallback : Posterior A) (Γ : Channel A) (cal : Calibrated Γ (marginal hd π))
    (sym : ∀ a, supply hd π (rev a) = supply hd π a)
    (hp : ∀ a, 0 < (marginal hd π).w a) (a : A) :
    ∫ q, q.val a ∂macroUpdate hd π rev fallback Γ = (marginal hd π).w a := by
  unfold macroUpdate updateMeasure
  have fin (t : FactoryPort l) : IsFiniteMeasure
    (ENNReal.ofReal (socketWeight hd t) • starPush Γ (macroRaw hd π rev t)
      (macroRaw_nonneg hd π rev t) fallback) := by
    have := starPush_finite Γ (macroRaw hd π rev t) (macroRaw_nonneg hd π rev t) fallback
    exact MeasureTheory.Measure.smul_finite _ ENNReal.ofReal_ne_top
  have hInt (t : FactoryPort l) : Integrable (fun q : Posterior A => q.val a)
      (ENNReal.ofReal (socketWeight hd t) • starPush Γ (macroRaw hd π rev t)
        (macroRaw_nonneg hd π rev t) fallback) := by
    let g := (clippedCoord a).compContinuous subtypeRead
    have h : (g : Posterior A → ℝ) = fun q => q.val a := by
      funext q
      exact clippedCoord_on_simplex a q
    rw [← h]
    exact g.integrable _
  rw [integral_finsetSum_measure (fun t _ => hInt t)]
  have each (t : FactoryPort l) : (∫ q, (q : Posterior A).val a
      ∂starPush Γ (macroRaw hd π rev t) (macroRaw_nonneg hd π rev t) fallback) =
      avg (π t.1) (fun w => if (w t.2).tag = a then 1 else 0) := by
    exact (factoryStarPush_coordinate Γ (marginal hd π) cal rev sym hp (tagWord π t.1)
      t.2 fallback a).trans (tagWord_coordinate π t a)
  simp_rw [integral_smul_measure, ENNReal.toReal_ofReal (socketWeight_nonneg hd _), smul_eq_mul, each]
  rw [Fintype.sum_sigma]
  unfold Macro.marginal supply palm Probe.avg socketWeight
  apply Finset.sum_congr rfl
  intro j _
  dsimp only
  let c (i : Fin (j.val + 1)) (w : Star l A k j) : ℝ :=
    if (w i).tag = a then 1 else 0
  change (∑ i, (tag hd l).w j / ((j.val : ℝ) + 1) * ∑ w, (π j).w w * c i w) =
    (tag hd l).w j * ∑ w, (π j).w w * ((∑ i, c i w) / ((j.val : ℝ) + 1))
  have hs : (∑ i, ∑ w : Star l A k j, (π j).w w * c i w) =
      ∑ w : Star l A k j, ∑ i, (π j).w w * c i w :=
    Finset.sum_comm (f := fun i (w : Star l A k j) => (π j).w w * c i w)
  rw [← Finset.mul_sum, hs]
  simp_rw [← Finset.mul_sum]
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  ring

local instance : MeasurableSpace (Channel A) := borel _
local instance : BorelSpace (Channel A) := ⟨rfl⟩

/-- This uses genuine socket tags, projected fresh words and their
Palm prior; only the physical comparison error in (2) is external. -/
theorem ae_macro_fixed_of_residual (hd : 0 < d) (π : Stars l A k) (rev : A → A)
    (fallback : Posterior A) {Z₀ : Type} {F : Filter Z₀} [NeBot F]
    {μ : ProbabilityMeasure (Channel A)} {u : Z₀ → ProbabilityMeasure (Channel A)}
    (hμ : Tendsto u F (𝓝 μ))
    (h : ∀ (j : A →₀ ℕ) (g : (Channel A) →ᵇ ℝ),
      Tendsto (fun n => ∫ Γ, residual (socketWeight hd) (macroRaw hd π rev)
        (clippedMonomial j) Γ * g Γ ∂(u n : Measure (Channel A))) F (𝓝 0)) :
    ∀ᵐ Γ ∂(μ : Measure (Channel A)), macroUpdate hd π rev fallback Γ = (Γ : Measure (Posterior A)) :=
  ae_weighted_fixed_of_multiplier_residual hμ (socketWeight hd) (socketWeight_nonneg hd)
    (macroRaw hd π rev) (macroRaw_nonneg hd π rev) fallback h

end Response.ERLower.ReportFixed

#print axioms Response.ERLower.ReportFixed.socketWeight_total
#print axioms Response.ERLower.ReportFixed.macroUpdate_coordinate
#print axioms Response.ERLower.ReportFixed.ae_macro_fixed_of_residual
