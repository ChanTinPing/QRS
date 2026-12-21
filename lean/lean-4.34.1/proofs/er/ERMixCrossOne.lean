module

public import ERMixRate
@[expose] public section

/-! One-input square-root estimates in terms of the deficit of a
colour. No near-disclosure assumption is needed in these bounds. -/
noncomputable section
namespace Response.ERLower.Mixed
open Finset Response.ER QRSColour Response.ER.Probe
open scoped Classical

variable {k : ℕ} {d : ℝ} (G : Chart.Grid k)
open Real
namespace Cross
variable (h : Scale k d)

def loss (a : Fin k) := r G - t G a a
def root (a : Fin k) (z : G.D × G.X) := √(1-P G a z)
def K (a : Fin k) := exp (4*log k*√(loss G a))

theorem root_unit (a : Fin k) (z) : root G a z ∈ Set.Icc (0:ℝ) 1 :=
  ⟨sqrt_nonneg _, Real.sqrt_le_iff.mpr ⟨zero_le_one,by linarith [(P_unit G a z).1]⟩⟩

theorem root_sq (a : Fin k) (z) : root G a z ^ 2 = 1-P G a z :=
  Real.sq_sqrt (sub_nonneg.mpr (P_unit G a z).2)

theorem root_floor (a : Fin k) (z) : 1-P G a z ≤ root G a z := by
  nlinarith [(root_unit G a z).1,(root_unit G a z).2,root_sq G a z]

theorem loss_eq (a : Fin k) :
    loss G a = (k:ℝ)*avg G.joint (fun z => P G a z * (1-P G a z)) := by
  simp only [loss,mul_sub,mul_one,avg_sub,avg_P,r,t]

theorem loss_nn (a : Fin k) : 0 ≤ loss G a := by
  rw [loss_eq]
  exact mul_nonneg (Nat.cast_nonneg _) (Probe.nonneg _ fun z =>
    mul_nonneg (P_unit G a z).1 (sub_nonneg.mpr (P_unit G a z).2))

theorem overlap (a b : Fin k) (hab : a ≠ b) : t G a b ≤ loss G a := by
  rw [loss_eq,t]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  refine Probe.mono _ fun z => mul_le_mul_of_nonneg_left ?_ (P_unit G a z).1
  have e := sum_le_sum_of_subset_of_nonneg (f:=(G.post z.2).p) (subset_univ {a,b})
    (fun i _ _ => (G.post z.2).nn i)
  rw [sum_pair hab] at e
  exact le_sub_iff_add_le'.mpr (e.trans (G.post z.2).sub)

include h

theorem loss_sqrt (a : Fin k) : loss G a ≤ √(loss G a) := by
  have h1 : loss G a ≤ 1 := (sub_le_self _ (t_nn G a a)).trans (r_unit G h.hk).2
  exact (Real.le_sqrt (loss_nn G a) (loss_nn G a)).mpr (by nlinarith [loss_nn G a])

theorem root_mean (a : Fin k) :
    (k:ℝ) * avg G.joint (root G a) ≤ k - r G + √(loss G a) := by
  let p₁ z := √(P G a z)
  let p₂ z := √(P G a z) * root G a z
  have eq (z) : p₁ z * p₁ z = P G a z := Real.mul_self_sqrt (P_unit G a z).1
  have eq' (z) : p₂ z * p₂ z = P G a z * (1-P G a z) := by
    unfold p₂
    rw [mul_mul_mul_comm,Real.mul_self_sqrt (P_unit G a z).1,← sq,root_sq]
  have ee := avg_cs G.joint p₁ p₂
  simp_rw [eq,eq'] at ee
  have bound : (k:ℝ)*avg G.joint (fun z => p₁ z * p₂ z) ≤ √(loss G a) := by
    apply le_sqrt_of_sq_le
    rw [mul_pow]
    refine (mul_le_mul_of_nonneg_left ee (sq_nonneg _)).trans ?_
    rw [pow_two, mul_mul_mul_comm,avg_P,← r,← loss_eq]
    exact mul_le_of_le_one_left (loss_nn G a) (r_unit G h.hk).2
  have le : avg G.joint (root G a) ≤
      avg G.joint (fun z => 1-P G a z + p₁ z * p₂ z) := by
    refine Probe.mono _ fun z => ?_
    change root G a z ≤ 1-P G a z + p₁ z * (p₁ z * root G a z)
    rw [← mul_assoc,eq]
    nlinarith [(P_unit G a z).2,(root_unit G a z).2]
  rw [Probe.add,avg_sub,avg_const,avg_P] at le
  rw [r]
  linarith only [bound,mul_le_mul_of_nonneg_left le h.kp.le]

theorem pair_mean (a b : Fin k) (hab : a ≠ b)
    (f : G.D × G.X → ℝ) {e : ℝ} (hf : ∀ z, 1-P G b z ≤ f z)
    (hm : (k:ℝ)*avg G.joint f ≤ k - r G + e) :
    (k:ℝ)*avg G.joint (fun z => root G a z * f z) ≤
      k - 2*r G + 2*√(loss G a) + e := by
  have lhs := Probe.mono G.joint (f:=fun z => root G a z * f z)
    (g:=fun z => root G a z + f z - 1 + P G a z * P G b z)
    fun z => by
      have h₁ := sub_nonneg.mpr (root_unit G a z).2
      have h₂ := sub_le_iff_le_add'.mpr (show (1:ℝ) ≤ P G b z + f z by linarith [hf z])
      have h₃ : 1 - root G a z ≤ P G a z := by linarith [root_floor G a z]
      nlinarith only [mul_le_mul_of_nonneg_left h₂ h₁,
        mul_le_mul_of_nonneg_right h₃ (P_unit G b z).1]
  rw [Probe.add,avg_sub,Probe.add,avg_const] at lhs
  have cr := (overlap G a b hab).trans (loss_sqrt G h a)
  unfold t at cr
  linarith only [mul_le_mul_of_nonneg_left lhs h.kp.le,cr,hm,root_mean G h a]

#print axioms pair_mean

end Cross
end Response.ERLower.Mixed
