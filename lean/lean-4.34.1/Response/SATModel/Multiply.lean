module

public import Response.SATModel.Walls
@[expose] public section

/-!
# Nonexpansion for an independent product

The test is a finite packet, not an absolute sum of its coefficients.
In particular no inverse probability multiplies the comparison, even
when the spectator can be arbitrarily close to zero.
-/
noncomputable section
namespace Response.SATModel.Field
open MeasureTheory Real Finsupp Finset
open ER (Law UnitInterval)
open SAT (Input independent fullValue mult pushScalar)
open SATSign (invValue invValue_meas)
open scoped RealInnerProductSpace

variable {P Q R : Law}

theorem Alive.product (hp : Alive P) (hq : Alive Q) :
    Alive (pushScalar SAT.mult_cont P Q) := by
  refine ⟨positive_product hp.1 hq.1,?_⟩
  change Integrable invValue ((independent P Q).map (Function.uncurry mult))
  apply (integrable_map_measure invValue_meas.aestronglyMeasurable
    SAT.mult_cont.measurable.aemeasurable).2
  convert hp.2.mul_prod hq.2 using 1
  · funext p
    exact mul_inv _ _
  · rfl

theorem mult_commute (P Q : Law) :
    pushScalar SAT.mult_cont P Q = pushScalar SAT.mult_cont Q P := by
  apply moment_ext
  intro j
  rw [mult_moment,mult_moment,mul_comm]

namespace Packet

theorem bound {z : Space} {B : ℝ} (hb : 0 ≤ B)
    (h : ∀ x : Sample, ⟪Bridge.combine atom x,z⟫ ≤ ‖Bridge.combine atom x‖ * B) :
    ‖z‖ ≤ B := by
  have hh := dense_atoms.induction_on z (p := fun y => ⟪y,z⟫ ≤ ‖y‖*B)
    (isClosed_le (by fun_prop) (by fun_prop)) h
  rw [real_inner_self_eq_norm_sq, sq] at hh
  rcases (norm_nonneg z).eq_or_lt with hz|hz
  · rwa [← hz]
  exact le_of_mul_le_mul_left hh hz

def slice (x : Sample) (s : UnitInterval) := view x (s,fullValue)

theorem int_slice (x : Sample) {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {g : Ω → UnitInterval} (hg : Measurable g) :
    Integrable (fun u => slice x (g u)) μ :=
  int_view (hg.prodMk measurable_const) x

theorem slice_spec (x : Sample) (hp : Alive P) :
    ⟪Bridge.combine atom x,spectrum P⟫ = ∫ s,slice x s ∂P.toMeasure := by
  rw [spectrum,inner_int hp.letter]
  apply integral_congr_ae
  filter_upwards [hp.1] with s hs
  rw [letter_pos hs]
  simp only [Bridge.combine,linearCombination_apply,Finsupp.sum,sum_inner,real_inner_smul_left,
    atom_inner,slice,view]
  apply sum_congr rfl
  intro p _
  congr 1
  simp [hitCost,obs,SAT.report,SAT.update,SAT.force,SAT.W,fullValue]

theorem slice_prod (x : Sample) (hp : Alive P) (hr : Alive R) :
    ⟪Bridge.combine atom x,spectrum (pushScalar SAT.mult_cont P R)⟫ =
      ∫ u,slice x (mult u.1 u.2) ∂independent P R := by
  rw [slice_spec x (hp.product hr)]
  change (∫ s,slice x s ∂(independent P R).map (Function.uncurry mult)) = _
  exact integral_map SAT.mult_cont.measurable.aemeasurable
      (show Integrable (slice x) ((independent P R).map (Function.uncurry mult)) from
        int_slice x measurable_id).aestronglyMeasurable

theorem mix_near (hp : Alive P) (hq : Alive Q) (hr : Alive R) :
    ‖spectrum (pushScalar SAT.mult_cont P R) - spectrum (pushScalar SAT.mult_cont Q R)‖ ≤
      ‖spectrum P-spectrum Q‖ := by
  apply bound (norm_nonneg _)
  intro x
  rw [inner_sub_right,slice_prod x hp hr,slice_prod x hq hr]
  let f := fun u : Input => slice x (mult u.1 u.2)
  have hi (A : Law) : Integrable f (independent A R) := int_slice x SAT.mult_cont.measurable
  unfold independent
  rw [integral_prod_symm f (hi P), integral_prod_symm f (hi Q),
    ← integral_sub (hi P).integral_prod_right (hi Q).integral_prod_right]
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := ‖Bridge.combine atom x‖ * ‖spectrum P-spectrum Q‖)
    ?_).trans_eq (by simp)
  filter_upwards [hr.1] with r hr'
  rw [Real.norm_eq_abs]
  refine axis_laws (wall true ⟨r,hr'⟩) true (ray_zero true x) (norm_nonneg _)
    (ray_size true x).le hp hq (f := fun s => f (s,r)) ?_
  intro p
  rw [G_view]
  unfold f slice
  congr 1
  ext <;> simp [wall,place,step,mult,fullValue,mul_comm]

#print axioms mix_near
end Packet
end Response.SATModel.Field
