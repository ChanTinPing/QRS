module

public import SATMidModes
@[expose] public section

/-! The finitely supported count weights and the conjugated response. -/

noncomputable section
namespace Response.SATSign.Middle
open SAT
open Finset
open scoped RealInnerProductSpace

def gain : ℝ := 12.80036 / 0.9999
theorem gain_pos : 0 < gain := by unfold gain; norm_num

structure Mix (n : ℕ) where
  site : Fin n → Factor
  w : Fin n → ℝ
  nonneg : ∀ i, 0 ≤ w i
  upper : ∑ i, w i ≤ 1
  lower : ∀ k : ℕ, 0.01 ≤ ∑ i, w i * (site i).val^k

namespace Mix

variable {n : ℕ} (m : Mix n)

def level (k : ℕ) := ∑ i, m.w i * (m.site i).val^k

theorem level_pos (k : ℕ) : 0 < m.level k :=
  (show (0:ℝ) < 0.01 by norm_num).trans_le (m.lower k)

theorem level_le (k : ℕ) : m.level k ≤ 1 :=
  (sum_le_sum (fun i _ => mul_le_of_le_one_right (m.nonneg i)
    (pow_le_one₀ (m.site i).property.1 (m.site i).property.2 (n := k)))).trans m.upper

def full : Mult where
  weight := m.level
  bound := 1
  nn := zero_le_one
  le k := by rw [abs_of_pos (m.level_pos k)]; exact m.level_le k

def half : Mult where
  weight k := Real.sqrt (m.level k)
  bound := 1
  nn := zero_le_one
  le k := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (Real.sqrt_le_one.mpr (m.level_le k))

def undo : Mult where
  weight k := (Real.sqrt (m.level k))⁻¹
  bound := 10
  nn := by norm_num
  le k := by
    have hp := Real.sqrt_pos.mpr (m.level_pos k)
    rw [abs_of_pos (inv_pos.mpr hp),inv_le_iff_one_le_mul₀ hp]
    have h : 0.1 ≤ Real.sqrt (m.level k) := Real.le_sqrt_of_sq_le (by
      exact (show (0.1:ℝ)^2 ≤ 0.01 by norm_num).trans (m.lower k))
    linarith only [h]

theorem half_double (z : Space) : m.half.act (m.half.act z) = m.full.act z := by
  apply lp.ext
  funext i
  rw [Mult.coord,Mult.coord,Mult.coord,← mul_assoc,← sq]
  exact congrArg (· * z i) (Real.sq_sqrt (m.level_pos (degree i)).le)

theorem half_undo (z : Space) : m.half.act (m.undo.act z) = z := by
  apply lp.ext
  funext i
  rw [Mult.coord,Mult.coord,← mul_assoc]
  exact (congrArg (· * z i) (mul_inv_cancel₀ (Real.sqrt_pos.mpr
    (m.level_pos (degree i))).ne')).trans (one_mul _)

theorem full_atom (r : Place) :
    m.full.act (atom r) = ∑ i, m.w i • atom (damp (m.site i) r) := by
  apply lp.ext
  funext j
  let L : Space →L[ℝ] ℝ := lp.evalCLM ℝ (fun _ : Index => ℝ) 2 j
  change m.full.act (atom r) j = L _
  rw [Mult.coord,map_sum]
  simp_rw [← dilate_atom,map_smul,smul_eq_mul]
  change (∑ i, m.w i * (m.site i).val^(degree j)) * atom r j =
    ∑ i, m.w i * ((m.site i).val^(degree j) * atom r j)
  rw [Finset.sum_mul]
  simp only [mul_assoc]

def step : Space →L[ℝ] Space := gain • (m.half.act.comp (operator.comp m.half.act))

theorem step_apply (z : Space) : m.step z = gain • m.half.act (operator (m.half.act z)) := rfl

theorem step_symm (z y : Space) : ⟪m.step z,y⟫ = ⟪z,m.step y⟫ := by
  rw [step_apply,step_apply,real_inner_smul_left,real_inner_smul_right,
    m.half.symm,← m.half.symm z]
  exact congrArg (gain * ·) (operator_symm.isSymmetric _ _)

def eval (z : Space) (r : Place) : ℝ := ⟪z,m.half.act (atom r)⟫

theorem eval_eq (z : Space) (r : Place) : m.eval z r = ⟪m.half.act z,atom r⟫ :=
  (m.half.symm _ _).symm

theorem step_form (z : Space) :
    ⟪m.step (m.undo.act z),m.undo.act z⟫ = gain * ⟪z,operator z⟫ := by
  rw [step_apply,real_inner_smul_left,m.half.symm,half_undo,real_inner_comm]

end Mix
end Response.SATSign.Middle
