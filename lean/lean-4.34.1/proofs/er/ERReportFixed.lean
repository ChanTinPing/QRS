module

public import Response.ERLower.WeightedContinuity
public import Response.ERLower.FixedWitness
public import Response.ERLower.QRSColourCompact
public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.MeasureTheory.Measure.Prokhorov
@[expose] public section

open Filter MeasureTheory
open scoped Classical Topology BoundedContinuousFunction
noncomputable section

namespace Response.ERLower.ReportFixed

abbrev Posterior (A : Type) [Fintype A] := {x : A → ℝ // (∀ a, 0 ≤ x a) ∧ ∑ a, x a = 1}
abbrev Channel (A : Type) [Fintype A] := ProbabilityMeasure (Posterior A)

private theorem coord_le_one {A : Type} [Fintype A] (x : Posterior A) (a : A) :
    x.val a ≤ 1 :=
  (Finset.single_le_sum (fun b _ => x.property.1 b) (Finset.mem_univ a)).trans_eq x.property.2

instance posteriorCompact {A : Type} [Fintype A] : CompactSpace (Posterior A) := by
  classical
  have seq : {x : A → ℝ | (∀ a, 0 ≤ x a) ∧ ∑ a, x a = 1} =
      (⋂ a : A, {x | 0 ≤ x a}) ∩ {x | ∑ a, x a = 1} := by
    ext x
    simp
  have hc : IsCompact {x : A → ℝ | (∀ a, 0 ≤ x a) ∧ ∑ a, x a = 1} := by
    apply IsCompact.of_isClosed_subset (isCompact_Icc (a := (0 : A → ℝ)) (b := 1))
    · rw [seq]
      exact (isClosed_iInter fun a => isClosed_le continuous_const (continuous_apply a)).inter
        (isClosed_eq (continuous_finsetSum _ (fun a _ => continuous_apply a)) continuous_const)
    · intro x hx
      exact ⟨hx.1, fun a => coord_le_one ⟨x,hx⟩ a⟩
  exact isCompact_iff_compactSpace.mp hc


variable {A T : Type} [Fintype A] [Fintype T]
variable {I : T → Type} [∀ t, Fintype (I t)]

def subtypeRead : C(Posterior A, A → ℝ) := ⟨Subtype.val, continuous_subtypeVal⟩

def clippedCoord (a : A) : (A → ℝ) →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x => max 0 (min 1 (x a)),
      continuous_const.max (continuous_const.min (continuous_apply a))⟩ 1 (by
    intro x y
    change dist (max 0 (min 1 (x a))) (max 0 (min 1 (y a))) ≤ 1
    have h (z : A → ℝ) : max 0 (min 1 (z a)) ≤ 1 :=
      max_le (by norm_num) (min_le_left _ _)
    rw [Real.dist_eq, abs_le]
    constructor <;> have hx := h x <;> have hy := h y
    all_goals linarith [le_max_left 0 (min 1 (x a)), le_max_left 0 (min 1 (y a))])

def coordinates (a : A) : C(Posterior A, ℝ) :=
  ⟨fun x => x.val a, (continuous_apply a).comp continuous_subtypeVal⟩

def clippedMonomial (j : A →₀ ℕ) : (A → ℝ) →ᵇ ℝ :=
  ∏ a ∈ j.support, clippedCoord a ^ j a

theorem clippedCoord_on_simplex (a : A) (x : Posterior A) :
    clippedCoord a x.val = coordinates a x := by
  change max 0 (min 1 (x.val a)) = x.val a
  rw [min_eq_right (coord_le_one x a), max_eq_right (x.property.1 a)]

theorem clippedMonomial_on_simplex (j : A →₀ ℕ) (x : Posterior A) :
    clippedMonomial j x.val =
      QRSColour.monomialRead (coordinates (A := A)) j x := by
  simp [clippedMonomial, QRSColour.monomialRead, clippedCoord_on_simplex]

/-- Weighted read of a finite star: the omitted-letter posterior still
carries its actual survival mass. Same input law at all independent slots. -/
def updatedTest
    (socket : T → ℝ) (raw : (t : T) → C(I t → Posterior A, A → ℝ))
    (Γ : Channel A) (f : (A → ℝ) →ᵇ ℝ) : ℝ :=
  ∑ t, socket t * ∫ y, massTest (raw t) f y ∂(ProbabilityMeasure.pi (fun _ : I t => Γ))

theorem updatedTest_continuous
    (socket : T → ℝ) (raw : (t : T) → C(I t → Posterior A, A → ℝ))
    (f : (A → ℝ) →ᵇ ℝ) :
    Continuous (fun Γ : Channel A => updatedTest socket raw Γ f) := by
  unfold updatedTest
  apply continuous_finsetSum
  intro t _
  exact continuous_const.mul (independent_massTest_continuous (raw t) (raw t).continuous f)

def residual
    (socket : T → ℝ) (raw : (t : T) → C(I t → Posterior A, A → ℝ))
    (f : (A → ℝ) →ᵇ ℝ) : (Channel A) →ᵇ ℝ := by
  apply BoundedContinuousFunction.mkOfCompact
  refine ⟨fun Γ => (∫ x, f x.val ∂(Γ : Measure (Posterior A))) - updatedTest socket raw Γ f, ?_⟩
  apply Continuous.sub _ (updatedTest_continuous socket raw f)
  apply continuous_iff_continuousAt.mpr
  intro Γ
  exact (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
    (tendsto_id : Tendsto (id : Channel A → Channel A) (𝓝 Γ) (𝓝 Γ)))
      (f.compContinuous subtypeRead)

-- The outer law uses the weak Borel structure; the inner simplex retains
-- its usual subtype Borel structure.
local instance : MeasurableSpace (Channel A) := borel _
local instance : BorelSpace (Channel A) := ⟨rfl⟩
local instance : Countable (A →₀ ℕ) :=
  (show Function.Injective (fun j : A →₀ ℕ => (j : A → ℕ)) from
    fun _ _ h => Finsupp.ext (congrFun h)).countable

/-- The fixed-report step of (2). The remaining actual-row input is
exactly the common-input multiplier identity. A reported update law
must have the advertised weighted single-star read. -/
theorem ae_fixed_of_multiplier_residual
    {Z : Type} {F : Filter Z} [NeBot F]
    {μ : ProbabilityMeasure (Channel A)} {u : Z → ProbabilityMeasure (Channel A)}
    (hμ : Tendsto u F (𝓝 μ))
    (socket : T → ℝ) (raw : (t : T) → C(I t → Posterior A, A → ℝ))
    (update : Channel A → Channel A)
    (hread : ∀ Γ f, (∫ x, f x.val ∂((update Γ : Channel A) : Measure (Posterior A))) =
      updatedTest socket raw Γ f)
    (h : ∀ (j : A →₀ ℕ) (g : (Channel A) →ᵇ ℝ),
      Tendsto (fun n => ∫ Γ, residual socket raw (clippedMonomial j) Γ * g Γ
        ∂(u n : Measure (Channel A))) F (𝓝 0)) :
    ∀ᵐ Γ ∂(μ : Measure (Channel A)), update Γ = Γ := by
  apply support_fixed_of_multipliers hμ update
    (fun j => residual socket raw (clippedMonomial j))
  · intro Γ he
    apply QRSColour.compact_report_ext (update Γ) Γ (coordinates (A := A))
    · intro x y hn
      by_contra! ht
      apply hn
      exact Subtype.ext (funext ht)
    · intro j
      have hj := he j
      change (∫ x, clippedMonomial j x.val ∂(Γ : Measure (Posterior A))) -
        updatedTest socket raw Γ (clippedMonomial j) = 0 at hj
      rw [← hread Γ (clippedMonomial j)] at hj
      simp_rw [clippedMonomial_on_simplex] at hj
      exact (sub_eq_zero.mp hj).symm
  · exact h

end Response.ERLower.ReportFixed

#print axioms Response.ERLower.ReportFixed.updatedTest_continuous
#print axioms Response.ERLower.ReportFixed.ae_fixed_of_multiplier_residual
