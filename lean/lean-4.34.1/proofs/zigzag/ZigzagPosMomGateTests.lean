module

public import ZigzagPosMomGateBound
@[expose] public section

/-! The gate is a linear combination of finitely many one-sided
Laplace tests, all at nonnegative, fixed, real arguments. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair
open Residue

namespace CountGate

def test (t y : ℝ) := exp (-t*y)

inductive Combo : (ℝ → ℝ) → Prop
  | atom (t : ℝ) (ht : 0 ≤ t) : Combo (test t)
  | add {f g : ℝ → ℝ} : Combo f → Combo g → Combo (fun y => f y+g y)
  | scale (c : ℝ) {f : ℝ → ℝ} : Combo f → Combo (fun y => c*f y)

variable {f g : ℝ → ℝ}
theorem Combo.constant (c : ℝ) : Combo (fun _ => c) := by
  simpa only [test,neg_zero,zero_mul,exp_zero,mul_one] using (Combo.atom 0 le_rfl).scale c

theorem Combo.sub (hf : Combo f) (hg : Combo g) : Combo (fun y => f y-g y) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using hf.add (hg.scale (-1))

theorem Combo.times (hf : Combo f) (hg : Combo g) : Combo (fun y => f y*g y) := by
  induction hf with
  | atom t ht =>
    induction hg with
    | atom s hs =>
      have e : (fun y => test t y * test s y) = test (t+s) := by
        funext y
        rw [test,test,test,← exp_add,neg_add,add_mul]
      rw [e]
      exact Combo.atom _ (add_nonneg ht hs)
    | add _ _ p q => simpa only [mul_add] using p.add q
    | scale c _ p =>
      simp_rw [mul_left_comm (test t _) c]
      exact p.scale _
  | add _ _ p q => simpa only [add_mul] using p.add q
  | scale c _ p => simpa only [mul_assoc] using p.scale c

theorem Combo.pow (hf : Combo f) (n : ℕ) : Combo (fun y => f y^n) := by
  induction n with
  | zero => simpa only [pow_zero] using (show Combo (fun _ => (1:ℝ)) from Combo.constant _)
  | succ n ih => simpa only [pow_succ] using ih.times hf

theorem Combo.boost_iter (hf : Combo f) (r : ℕ) : Combo (fun y => boost^[r] (f y)) := by
  induction r with
  | zero => exact hf
  | succ r ih =>
    simp_rw [Function.iterate_succ_apply',boost,div_eq_mul_inv,mul_assoc]
    exact ((Combo.constant 9).times (ih.times (Combo.constant _))).sub
      ((Combo.constant 27).times ((ih.pow 3).times (Combo.constant _)))

theorem Combo.finish_iter (hf : Combo f) (j : ℕ) : Combo (fun y => finish^[j] (f y)) := by
  induction j with
  | zero => exact hf
  | succ j ih =>
    simp_rw [Function.iterate_succ_apply',finish,div_eq_mul_inv]
    exact ((ih.scale 3).sub (ih.pow 3)).times (Combo.constant _)

theorem combo_gate (r j : ℕ) (z : ℝ) {δ : ℝ} (dp : 0 < δ) : Combo (gate r j z δ) := by
  have p : Combo (probe r z δ) := by
    have e : probe r z δ = fun y => (1-exp (slope r δ*z)*test (slope r δ) y)*(8:ℝ)⁻¹ := by
      funext y
      rw [probe,test,← exp_add,mul_sub,neg_mul,← sub_eq_add_neg,div_eq_mul_inv]
    rw [e]
    exact ((Combo.constant 1).sub ((Combo.atom (slope r δ) (by unfold slope; positivity)).scale _)).times
      (Combo.constant _)
  have a := (p.boost_iter r).finish_iter j
  unfold gate approx
  simp only [div_eq_mul_inv]
  exact (((Combo.constant 1).add a).times (Combo.constant _)).pow 2

#print axioms combo_gate
def target (t : ℝ) := exp (t^2/2)

theorem factor_small (j : ℕ) (z : ℝ) {δ ε : ℝ} (ep : 0 < ε) :
    ∃ r : ℕ, 8 ≤ (2:ℝ)^r ∧ factor r j z δ*target (rate r j δ) ≤ ε := by
  have hp : 0 < log 4 := log_pos (by norm_num)
  have s : Tendsto (fun r : ℕ => slope r δ*z) atTop (𝓝 0) := by
    have q := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)).const_mul (8*z/δ)
    rw [mul_zero] at q
    exact q.congr' (Eventually.of_forall fun r => by
      unfold slope
      rw [div_pow,one_pow]
      ring)
  have d : Tendsto (fun r : ℕ => (degree r j:ℝ)*(slope r δ)^2/2) atTop (𝓝 0) := by
    have q := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 3/4)
      (by norm_num)).const_mul ((3:ℝ)^j*64/δ^2)
    rw [mul_zero] at q
    exact q.congr' (Eventually.of_forall fun r => by
      unfold degree slope
      push_cast
      rw [div_pow,show (4:ℝ) = 2^2 by norm_num,← pow_mul, mul_comm 2 r,pow_mul]
      ring)
  have unb : Tendsto (fun r => (degree r j:ℝ)) atTop atTop := by
    simp only [degree,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    exact ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<3)).atTop_mul_const
      (by positivity : (0:ℝ)<3^j)).atTop_mul_const (by norm_num)
  have cost : Tendsto (fun r => exp (-(log 4/3)*(degree r j:ℝ))) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (unb.const_mul_atTop_of_neg (by linarith : -(log 4/3)<0))
  have a := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)
  have e : 0 < log 4/3 := by positivity
  obtain ⟨r,h,h₁,h₂,h₃⟩ := ((a.eventually (eventually_ge_atTop 8)).and
    ((s.eventually (gt_mem_nhds e)).and
      ((d.eventually (gt_mem_nhds e)).and (cost.eventually (gt_mem_nhds ep))))).exists
  refine ⟨r,h,le_trans ?_ h₃.le⟩
  rw [factor,target,← exp_add]
  apply exp_le_exp.mpr
  unfold rate
  have dn := Nat.cast_nonneg (α:=ℝ) (degree r j)
  linarith only [mul_le_mul_of_nonneg_left h₁.le dn,mul_le_mul_of_nonneg_left h₂.le dn]

#print axioms factor_small
end CountGate

end Response.Zigzag.Replica.FibreRepair
