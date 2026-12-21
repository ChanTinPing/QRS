module

public import SATMidOrbit
public import SATMidMix
@[expose] public section

/-! Bounded test functions imply diagonal and off-diagonal quadratic
estimates by iteration of the symmetric conjugated operator. -/

noncomputable section
namespace Response.SATSign.Middle
open MeasureTheory
open SAT
open scoped RealInnerProductSpace
attribute [local instance] arm_prob

theorem operator_off {z : Space} (hz : z ∈ off) : operator z ∈ off := by
  apply (off_iff _).mpr
  intro p
  have hh : ⟪operator z,axis p⟫ = ⟪z,operator (axis p)⟫ :=
    operator_symm.isSymmetric _ _
  have he (e : Bool) : ⟪z,averaged e (p,p)⟫ = 0 := by
    rw [averaged_inner]
    apply integral_eq_zero_of_ae
    refine Filter.Eventually.of_forall fun u => ?_
    change ⟪z,turned e (readArms u) (p,p)⟫ = 0
    rw [turned,real_inner_smul_right]
    exact mul_eq_zero_of_right _ ((off_iff _).mp hz (move e (readArms u) p))
  rw [hh,axis,operator_atom,inner_add_right,he,he,add_zero]

namespace Mix
variable {n : ℕ} (m : Mix n)

theorem step_off {z : Space} (hz : z ∈ off) : m.step z ∈ off := by
  rw [step_apply]
  exact off.smul_mem _ (m.half.off_mem (operator_off (m.half.off_mem hz)))

theorem step_iter_off {z : Space} (hz : z ∈ off) (k : ℕ) : m.step^[k] z ∈ off := by
  induction k with
  | zero => exact hz
  | succ k ih => rw [Function.iterate_succ_apply']; exact m.step_off ih

def Controls (m : Mix n) (z : Space) (h : Place → ℝ) (C : ℝ) :=
  ∀ r, |m.eval z r| ≤ C*h r

def Propagates (m : Mix n) (h : Place → ℝ) :=
  ∀ z C, 0 ≤ C → m.Controls z h C → m.Controls (m.step z) h C

def ControlsAxis (m : Mix n) (z : Space) (h : Param → ℝ) (C : ℝ) :=
  ∀ p, |m.eval z (p,p)| ≤ C*h p

def PropagatesAxis (m : Mix n) (h : Param → ℝ) :=
  ∀ z C, 0 ≤ C → m.ControlsAxis z h C → m.ControlsAxis (m.step z) h C

theorem stable_off {h : Place → ℝ} (hh : m.Propagates h)
    (r : Place) {C : ℝ} (hC : 0 ≤ C)
    (hin : m.Controls (off.starProjection (m.half.act (atom r))) h C) :
    off.starProjection (m.half.act (atom r)) ∈ stableOrbit m.step := by
  let z := off.starProjection (m.half.act (atom r))
  have hi (k : ℕ) : m.Controls (m.step^[k] z) h C := by
    induction k with
    | zero => exact hin
    | succ k ih => rw [Function.iterate_succ_apply']; exact hh _ C hC ih
  apply stable_of_inner m.step_symm z (C*h r)
  intro k
  have hy : m.step^[k] z ∈ off := m.step_iter_off (off.starProjection_apply_mem _) _
  have he : ⟪m.step^[k] z,z⟫ = m.eval (m.step^[k] z) r := by
    have h₁ : ⟪off.starProjection (m.step^[k] z),m.half.act (atom r)⟫ =
        ⟪m.step^[k] z,z⟫ := off.starProjection_isSymmetric _ _
    rw [← h₁,(off.starProjection_eq_self_iff.mpr hy)]
    rfl
  rw [he]
  exact hi k r

theorem stable_axis {h : Param → ℝ} (hh : m.PropagatesAxis h)
    (p : Param) {C : ℝ} (hC : 0 ≤ C)
    (hin : m.ControlsAxis (m.half.act (axis p)) h C) :
    m.half.act (axis p) ∈ stableOrbit m.step := by
  have hi (k : ℕ) : m.ControlsAxis (m.step^[k] (m.half.act (axis p))) h C := by
    induction k with
    | zero => exact hin
    | succ k ih => rw [Function.iterate_succ_apply']; exact hh _ C hC ih
  exact stable_of_inner m.step_symm _ (C*h p) fun k => hi k p

end Mix
end Response.SATSign.Middle
