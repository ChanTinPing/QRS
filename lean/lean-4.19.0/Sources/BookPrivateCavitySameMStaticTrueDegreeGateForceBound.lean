module

public import BookPrivateCavitySameMStaticTrueDegreeGateClampedODE
@[expose] public section

namespace JSP960.BookPrivateCavity
open MeasureTheory Set Finset Filter intervalIntegral NormedSpace
open JSP960.BookJointSurvival JSP960.BookPrivateCavity.SameM.DegreeEnergy
open scoped ENNReal BigOperators Topology Classical
noncomputable section
variable {E T : Type} [DecidableEq T] [Fintype E] [Fintype T]

theorem degree_gate_clamped_force_bound (C : Catalog (E := E) (T := T))
    (H : ∀ e q,q∈C.offers e→q∈C.offers (C.left e q) ∧ q∈C.offers (C.right e q))
    (τ : T) (a : ℝ≥0∞) (h : ℝ) (hh : 0<h)
    (Z : ℝ→E→ℝ) (U : ℝ→C.GateMark→ℝ) (s : ℝ) (ρ : ℝ) (hρ : 0≤ρ) (hρ' : ρ≤1/4)
    (hBall : ‖Z s‖+‖U s‖≤ρ)
    (hFew : ∀ e,(((C.degreeGateIncidence H).faces e).filter (fun i=>C.degreeGateIncidenceWeight τ a i≠1)).card≤3) :
    ‖C.degreeGateCavityForce H τ a h Z U s‖≤96/h := by
  let R := C.degreeGateIncidence H
  let w := C.degreeGateIncidenceWeight τ a
  let W (i : C.GateMark) := cavityFaceWeight (Z s (R.left i)) (Z s (R.right i))
    (U s (R.selfMark i)) (U s (R.leftMark i)) (U s (R.rightMark i))
  have hz (e : E) : |Z s e|≤ρ :=
    (norm_le_pi_norm (Z s) e).trans (by linarith only [hBall,norm_nonneg (U s)])
  have hu (i : C.GateMark) : |U s i|≤ρ :=
    (norm_le_pi_norm (U s) i).trans (by linarith only [hBall,norm_nonneg (Z s)])
  have hW (i : C.GateMark) : |W i|≤32 :=
    degree_gate_face_weight_small_ball hρ hρ' (hz _) (hz _) (hu _) (hu _) (hu _)
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 96/h)).mpr
  intro e
  change |-(∑ i∈R.faces e,(w i-1)*W i)/h|≤_
  rw [abs_div,abs_neg,abs_of_pos hh]
  apply div_le_div_of_nonneg_right _ hh.le
  have hf : ∑ i∈(R.faces e).filter (fun j=>w j≠1),(w i-1)*W i =
      ∑ i∈R.faces e,(w i-1)*W i := by
    apply Finset.sum_subset (filter_subset _ _)
    intro i hi hNo
    have hOne : w i=1 := by simpa[hi] using hNo
    simp [hOne]
  rw [←hf]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ _i∈(R.faces e).filter (fun j=>w j≠1),(32:ℝ) := by
      apply Finset.sum_le_sum
      intro i hi
      have hiUnit : w i∈Set.Icc (0:ℝ) 1 := degree_gate_child_weight_unit C τ a i.1.1 i.1.2
      rw [abs_mul]
      have hL : |w i-1|≤1 := abs_le.mpr ⟨by linarith [hiUnit.1],by linarith [hiUnit.2]⟩
      exact (mul_le_mul_of_nonneg_right hL (abs_nonneg _)).trans (by simpa using hW i)
    _ = (((R.faces e).filter (fun j=>w j≠1)).card:ℝ)*32 := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ 96 := by
      have hFew' : (((R.faces e).filter (fun j=>w j≠1)).card:ℝ)≤3 := by exact_mod_cast hFew e
      linarith

end
end JSP960.BookPrivateCavity
