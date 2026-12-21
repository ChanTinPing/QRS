module

public import FVGibbsCode
public import Mathlib.MeasureTheory.Measure.Tilted
@[expose] public section

/-! # Finite changes of the coupling array act on all spin laws

The array contains all ordered pairs, but only increasing pairs have
nonzero coefficients. The exponential tilt below therefore counts
each physical bond once. It is defined on every probability measure on
the configuration space, independently of a limiting procedure.
-/

namespace FVGibbs.Metastate
open MeasureTheory Real Filter FVExterior SpinReweight
open InfiniteExterior (Ω)
open scoped Topology
noncomputable section

variable (β σ : ℝ) (F : Finset Key) (ω s : Ω)

/-- The change of the dimensionless Hamiltonian, supported on F. -/
def potential (x : Config) :=
  ∑ e ∈ F, BoundaryTail.shift β σ ω e (s e) * (spin x e.1 * spin x e.2)

theorem potential_continuous : Continuous (potential β σ F ω s) := by
  unfold potential
  exact continuous_finsetSum _ fun e _ => continuous_const.mul
    ((continuous_spin _).mul (continuous_spin _))

theorem weight_integrable (p : State) :
    Integrable (fun x => exp (potential β σ F ω s x)) (p : Measure Config) :=
  (potential_continuous β σ F ω s).rexp.integrable_of_hasCompactSupport (.of_compactSpace _)

/-- Reweight by the exact likelihood ratio, normalized under p. -/
def T (p : State) : State :=
  ⟨(p : Measure Config).tilted (potential β σ F ω s),
    isProbabilityMeasure_tilted (weight_integrable β σ F ω s p)⟩

theorem integral_T (p : State) (f : Config → ℝ) :
    (∫ x, f x ∂(T β σ F ω s p : Measure Config)) =
      (∫ x, exp (potential β σ F ω s x) * f x ∂(p : Measure Config)) /
        (∫ x, exp (potential β σ F ω s x) ∂(p : Measure Config)) := by
  change (∫ x, f x ∂(p : Measure Config).tilted _) = _
  rw [integral_tilted, ← integral_div]
  simp only [smul_eq_mul, div_mul_eq_mul_div]

theorem T_inverse (p : State) : T β σ F s ω (T β σ F ω s p) = p := by
  have he : potential β σ F s ω = -potential β σ F ω s := by
    funext x
    rw [Pi.neg_apply, potential, potential, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun e _ => by unfold BoundaryTail.shift; split <;> ring
  apply ProbabilityMeasure.toMeasure_injective
  change ((p : Measure Config).tilted (potential β σ F ω s)).tilted (potential β σ F s ω) = _
  rw [he]
  exact tilted_neg_same (weight_integrable β σ F ω s p)

theorem T_empty (p : State) : T β σ ∅ ω s p = p := by
  apply ProbabilityMeasure.toMeasure_injective
  change (p : Measure Config).tilted (potential β σ ∅ ω s) = _
  rw [show potential β σ ∅ ω s = 0 by ext; simp [potential], tilted_zero]

theorem T_insert {e : Key} (he : e ∉ F) (p : State) :
    T β σ (insert e F) ω s p = T β σ {e} ω s (T β σ F ω s p) := by
  have h : potential β σ (insert e F) ω s =
      potential β σ F ω s + potential β σ {e} ω s := by
    funext x
    simp [potential, Finset.sum_insert he, add_comm]
  apply ProbabilityMeasure.toMeasure_injective
  change (p : Measure Config).tilted (potential β σ (insert e F) ω s) =
    ((p : Measure Config).tilted (potential β σ F ω s)).tilted (potential β σ {e} ω s)
  rw [h, tilted_tilted (weight_integrable β σ F ω s p)]

private theorem factor (e : Key) (x : Config) :
    let r := BoundaryTail.shift β σ ω e (s e)
    exp (potential β σ {e} ω s x) = A r + B r * (spin x e.1 * spin x e.2) := by
  have h : |spin x e.1 * spin x e.2| = 1 := by
    simpa only [FVGibbs.word, List.map_cons, List.prod_cons, List.map_nil, List.prod_nil,
      mul_one] using bound_word x [e.1,e.2]
  simp only [potential, Finset.sum_singleton, split_exp h]

theorem denominator (r : ℝ) (p : State) (e : Key) :
    0 < A r + B r * code p [e.1,e.2] := by
  have h : |B r * code p [e.1,e.2]| ≤ |B r| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (code_bound p _)
  linarith only [(abs_le.mp h).1, SpinReweight.positive r]

/-- The one-edge formula needs just three spin moments. -/
theorem code_singleton (e : Key) (p : State) (w : List ℤ) :
    let r := BoundaryTail.shift β σ ω e (s e)
    code (T β σ {e} ω s p) w =
      (A r * code p w + B r * code p (e.1 :: e.2 :: w)) /
        (A r + B r * code p [e.1,e.2]) := by
  intro r
  have hi (u : List ℤ) : Integrable (fun x => FVGibbs.word x u) (p : Measure Config) :=
    (continuous_word u).integrable_of_hasCompactSupport (.of_compactSpace _)
  have h₁ (x : Config) : exp (potential β σ {e} ω s x) =
      A r + B r * FVGibbs.word x [e.1,e.2] := by
    rw [factor]
    simp [FVGibbs.word, r]
  have h₂ (x : Config) : exp (potential β σ {e} ω s x) * FVGibbs.word x w =
      A r * FVGibbs.word x w + B r * FVGibbs.word x (e.1 :: e.2 :: w) := by
    rw [factor]
    change (A r + B r * (spin x e.1 * spin x e.2)) * FVGibbs.word x w =
      A r * FVGibbs.word x w + B r * (spin x e.1 * (spin x e.2 * FVGibbs.word x w))
    ring
  unfold code
  rw [integral_T]
  simp_rw [h₂, h₁]
  rw [integral_add ((hi w).const_mul _) ((hi _).const_mul _),
    integral_add (integrable_const _) ((hi _).const_mul _), integral_const, probReal_univ,
    one_smul, integral_const_mul, integral_const_mul, integral_const_mul]

theorem T_reverse (p : State) : T β σ F ω s (reverse p) = reverse (T β σ F ω s p) := by
  induction F using Finset.induction_on with
  | empty => rw [T_empty, T_empty]
  | @insert e F he ih =>
    rw [T_insert _ _ _ _ _ he, T_insert _ _ _ _ _ he, ih]
    apply code_injective
    funext w
    simp only [code_reverse, code_singleton, List.length_cons, List.length_nil, pow_succ, pow_zero]
    ring

private theorem continuous_singleton (e : Key) {X : Type} [TopologicalSpace X]
    {u v : X → Ω} {f : X → State}
    (hu : Continuous u) (hv : Continuous v) (hf : Continuous f) :
    Continuous (fun x => T β σ {e} (u x) (v x) (f x)) := by
  let r := fun x => BoundaryTail.shift β σ (u x) e (v x e)
  have hr : Continuous r := by
    unfold r BoundaryTail.shift
    split <;> fun_prop
  have ha : Continuous (fun x => A (r x)) := by unfold A; fun_prop
  have hb : Continuous (fun x => B (r x)) := by unfold B; fun_prop
  have hc (w : List ℤ) : Continuous (fun x => code (f x) w) :=
    (continuous_apply w).comp (continuous_code.comp hf)
  apply continuous_iff_continuousAt.mpr
  intro x
  refine tendsto_iff_code.mpr fun w => ?_
  simp_rw [code_singleton]
  exact (((ha.mul (hc w)).add (hb.mul (hc _))).div (ha.add (hb.mul (hc _)))
    (fun y => (denominator (r y) (f y) e).ne')).continuousAt

/-- Joint weak continuity, including both disorder arrays. -/
theorem continuous_T :
    Continuous (fun z : (Ω × State) × Ω => T β σ F z.1.1 z.2 z.1.2) := by
  induction F using Finset.induction_on with
  | empty =>
    simp only [T_empty]
    exact continuous_snd.comp continuous_fst
  | @insert e F he ih =>
    simp_rw [T_insert β σ F _ _ he]
    exact continuous_singleton β σ e (continuous_fst.comp continuous_fst) continuous_snd ih

theorem continuous_fixed : Continuous (T β σ F ω s) := by
  have hc : Continuous (fun p : State => ((ω,p),s)) :=
    (continuous_const.prodMk continuous_id).prodMk continuous_const
  simpa only [Function.comp_def] using (continuous_T β σ F).comp hc

def tiltHomeomorph : State ≃ₜ State where
  toFun := T β σ F ω s
  invFun := T β σ F s ω
  left_inv := T_inverse β σ F ω s
  right_inv := T_inverse β σ F s ω
  continuous_toFun := continuous_fixed β σ F ω s
  continuous_invFun := continuous_fixed β σ F s ω

end
end FVGibbs.Metastate
