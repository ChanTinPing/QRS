module

public import SATMidStable
public import SATMidLipschitz
public import SATMidSecant
@[expose] public section

/-! Initial tests for the two supersolutions. The off-diagonal estimate
uses one difference, with no higher jets. -/

noncomputable section
namespace Response.SATSign.Middle
open SAT
open scoped RealInnerProductSpace

private theorem damp_norm (b : Factor) (hb : b.val < 1) (r : Place) :
    ‖atom (damp b r)‖ ≤ Real.sqrt (2/((1-b.val)^3*(1-b.val))) := by
  apply Real.le_sqrt_of_sq_le
  rw [← real_inner_self_eq_norm_sq,atom_inner]
  have hh (x : Param) : 1-b.val ≤ 1-(shrink b x).val*(shrink b x).val :=
    sub_le_sub_left ((mul_le_of_le_one_right (shrink b x).property.1
      (shrink b x).property.2.le).trans (mul_le_of_le_one_right b.property.1 x.property.2.le)) _
  have hp := sub_pos.mpr hb
  exact div_le_div_of_nonneg_left (by norm_num) (mul_pos (pow_pos hp _) hp)
    (mul_le_mul (pow_le_pow_left₀ hp.le (hh r.2) 3) (hh r.1) hp.le
      (pow_nonneg (hp.le.trans (hh _)) _))

namespace Mix

variable {n : ℕ} (m : Mix n)

theorem initial_axis {h : Param → ℝ} (hh : ∀ p, 1 ≤ h p) (p : Param) :
    ∃ C, 0 ≤ C ∧ m.ControlsAxis (m.half.act (axis p)) h C := by
  obtain ⟨b,s,hb,he⟩ := damped (p,p)
  let v := m.full.act (atom s)
  let C := Real.sqrt (2/((1-b.val)^3*(1-b.val)))
  have hC : 0 ≤ C := Real.sqrt_nonneg _
  refine ⟨‖v‖*C,by positivity,fun x => ?_⟩
  rw [eval_eq,half_double,axis,he,m.full.commute,(dilate b).symm,dilate_atom]
  exact ((abs_real_inner_le_norm v _).trans
    (mul_le_mul_of_nonneg_left (damp_norm b hb _) (norm_nonneg v))).trans
      (le_mul_of_one_le_right (by positivity) (hh x))

theorem initial_off {h : Place → ℝ} (hh : ∀ r, delta r ≤ h r) (r : Place) :
    ∃ C, 0 ≤ C ∧ m.Controls (off.starProjection (m.half.act (atom r))) h C := by
  obtain ⟨b,s,hb,he⟩ := damped r
  obtain ⟨C,hC,hL⟩ := atom_lipschitz b hb
  let v := off.starProjection (m.full.act (atom s))
  have hv : v ∈ off := off.starProjection_apply_mem _
  refine ⟨‖v‖*C,by positivity,fun u => ?_⟩
  have h₀ : ⟪v,atom (damp b (u.1,u.1))⟫ = 0 :=
    (off_iff _).mp hv (shrink b u.1)
  rw [eval_eq,← m.half.project,half_double,he,m.full.commute,(dilate b).project,
    (dilate b).symm,dilate_atom]
  change |⟪v,atom (damp b u)⟫| ≤ _
  rw [← sub_zero ⟪v,atom (damp b u)⟫,← h₀,← inner_sub_right,mul_assoc]
  exact (abs_real_inner_le_norm v _).trans (mul_le_mul_of_nonneg_left
    ((hL u).trans (mul_le_mul_of_nonneg_left (hh u) hC)) (norm_nonneg v))

theorem axis_bound {h : Param → ℝ} (hh : ∀ p, 1 ≤ h p) (hs : m.PropagatesAxis h)
    {z : Space} (hz : z ∈ central) :
    gain * ⟪z,operator z⟫ ≤ ‖m.undo.act z‖^2 := by
  let x := m.undo.act z
  have ha (p : Param) : m.half.act (axis p) ∈ stableOrbit m.step := by
    obtain ⟨_,hC,hi⟩ := m.initial_axis hh p
    exact m.stable_axis hs p hC hi
  have hmem : x ∈ (stableOrbit m.step).topologicalClosure := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure,Submodule.mem_orthogonal']
    intro y hy
    have h₁ : m.half.act y ∈ off := by
      rw [off_iff]
      intro p
      rw [Mult.symm]
      exact ((stableOrbit m.step).mem_orthogonal' y).mp hy _ (ha p)
    have h₂ : m.undo.act x ∈ central := m.undo.central_mem (m.undo.central_mem hz)
    rw [← m.half_undo x,m.half.symm]
    exact (off.mem_orthogonal' _).mp h₂ _ h₁
  rw [← step_form]
  exact (real_inner_le_norm _ _).trans
    ((mul_le_mul_of_nonneg_right (stable_contract m.step_symm hmem)
      (norm_nonneg x)).trans_eq (sq ‖x‖).symm)

theorem off_bound {h : Place → ℝ} (hh : ∀ r, delta r ≤ h r) (hs : m.Propagates h)
    {z : Space} (hz : z ∈ off) :
    gain * ⟪z,operator z⟫ ≤ ‖m.undo.act z‖^2 := by
  let x := m.undo.act z
  have ha (r : Place) : off.starProjection (m.half.act (atom r)) ∈ stableOrbit m.step := by
    obtain ⟨_,hC,hi⟩ := m.initial_off hh r
    exact m.stable_off hs r hC hi
  have hmem : x ∈ (stableOrbit m.step).topologicalClosure := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure,Submodule.mem_orthogonal]
    intro y hy
    have he : m.half.act (off.starProjection y) = 0 := by
      apply atom_separates
      intro r
      rw [Mult.symm]
      have h₁ : ⟪off.starProjection y,m.half.act (atom r)⟫ =
          ⟪y,off.starProjection (m.half.act (atom r))⟫ := off.starProjection_isSymmetric _ _
      rw [h₁]
      exact ((stableOrbit m.step).mem_orthogonal' y).mp hy _ (ha r)
    have h₂ : off.starProjection y = 0 := by
      rw [← m.half_undo (off.starProjection y),m.half.commute,he,map_zero]
    have h₃ : ⟪off.starProjection y,x⟫ = ⟪y,off.starProjection x⟫ :=
      off.starProjection_isSymmetric _ _
    rw [h₂,inner_zero_left,(off.starProjection_eq_self_iff.mpr (m.undo.off_mem hz))] at h₃
    exact h₃.symm
  rw [← step_form]
  exact (real_inner_le_norm _ _).trans
    ((mul_le_mul_of_nonneg_right (stable_contract m.step_symm hmem)
      (norm_nonneg x)).trans_eq (sq ‖x‖).symm)

end Mix
end Response.SATSign.Middle
