module

public import Response.SATModel.Packets
@[expose] public section

/-!
# A fixed-probe transfer from finite packets to input laws

For a fixed mass-zero test packet, its reading along a shifted axis is an
affine continuous functional of the survival moment vector. The estimate is
uniform in the shift. The additive constant drops out between two laws.
-/
noncomputable section
namespace Response.SATModel.Field
open MeasureTheory Real Finsupp Finset
open ER (Law UnitInterval)
open SAT (Input fullValue)
open scoped RealInnerProductSpace
namespace Packet

theorem moved_axis (u : Spot) (b : Bool) (y : Bag) (x : Sample) :
    G (shift u (ray b x)) y =
      linearCombination ℝ (fun p : Probe =>
        G (dot (place u (wall b p))) y - G (dot (place u base)) y) x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x z hx hz => simp only [map_add,LinearMap.add_apply,hx,hz]
  | single x c =>
    simp only [ray,linearCombination_single,map_smul,LinearMap.smul_apply,smul_eq_mul,
      spoke,map_sub,LinearMap.sub_apply,shift_dot]

theorem translate_bound (u : Spot) (b : Bool) {y : Bag} (hy : count y = 0)
    {B : ℝ} (hB : 0 ≤ B) (hb : G y y ≤ B^2) (x : Sample) :
    ‖G (shift u (ray b x)) y‖ ≤ B * ‖Bridge.combine atom x‖ := by
  rw [Real.norm_eq_abs]
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow,mul_comm (B^2)]
  have hm := ray_zero b x
  have hf := (count_shift u _).trans hm
  apply (G_cauchy hf hy).trans
  exact mul_le_mul ((G_shift u hm).trans_eq (ray_size b x)) hb (G_pos hy) (sq_nonneg _)

theorem affine_axis (u : Spot) (b : Bool) {y : Bag} (hy : count y = 0)
    {B : ℝ} (hB : 0 ≤ B) (hb : G y y ≤ B^2) :
    ∃ L : Space →L[ℝ] ℝ, (∀ x, ‖L x‖ ≤ B*‖x‖) ∧
      ∀ p, G (dot (place u (wall b p))) y = L (atom p) + G (dot (place u base)) y := by
  let a := G (dot (place u base)) y
  let f := linearCombination ℝ (fun p : Probe => G (dot (place u (wall b p))) y - a)
  have he (x : Sample) : ‖f x‖ ≤ B*‖Bridge.combine atom x‖ := by
    simpa only [moved_axis,f,a] using translate_bound u b hy hB hb x
  let L := f.extendOfNorm (Bridge.combine atom)
  have ha (x : Sample) : L (Bridge.combine atom x) = f x :=
    LinearMap.extendOfNorm_eq dense_atoms ⟨B,he⟩ x
  refine ⟨L,?_,?_⟩
  · intro x
    apply dense_atoms.induction_on x (p := fun z => ‖L z‖ ≤ B*‖z‖)
      (isClosed_le (by fun_prop) (by fun_prop))
    intro z
    rw [ha]
    exact he z
  intro p
  have hh := ha (single p 1)
  simp only [f,linearCombination_single,one_smul,a] at hh
  exact (eq_sub_iff_add_eq.mp hh).symm

theorem axis_laws (u : Spot) (b : Bool) {y : Bag} (hy : count y = 0)
    {B : ℝ} (hB : 0 ≤ B) (hb : G y y ≤ B^2)
    {P Q : Law} (hp : Alive P) (hq : Alive Q)
    {f : UnitInterval → ℝ}
    (he : ∀ p : Probe, f p.val = G (dot (place u (wall b p))) y) :
    |(∫ s,f s ∂P.toMeasure) - ∫ s,f s ∂Q.toMeasure| ≤ B * ‖spectrum P-spectrum Q‖ := by
  obtain ⟨L,hL,hg⟩ := affine_axis u b hy hB hb
  let a := G (dot (place u base)) y
  have hex {R : Law} (hr : Alive R) : (∫ s,f s ∂R.toMeasure) = L (spectrum R) + a := by
    have hu : f =ᵐ[R.toMeasure] fun s => L (letter s) + a := by
      filter_upwards [hr.1] with s hs
      rw [letter_pos hs]
      exact (he ⟨s,hs⟩).trans (hg _)
    rw [integral_congr_ae hu,integral_add (L.integrable_comp hr.letter) (integrable_const _),
      L.integral_comp_comm hr.letter,integral_const,probReal_univ,one_smul]
    rfl
  rw [hex hp,hex hq,add_sub_add_right_eq_sub,← map_sub,← Real.norm_eq_abs]
  exact hL _

#print axioms axis_laws
end Packet
end Response.SATModel.Field
