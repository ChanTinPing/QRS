module

public import ZigzagPosMomPlain
@[expose] public section

/-! A finite test transfer on a common event. The statistic need
not be normalized to mean one and no anti-concentration estimate
is used. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair
open Residue

namespace CountGate
variable {I J : Type} [Fintype I] [Fintype J]

theorem avg_mono {f g : I → ℝ} (h : ∀ i, f i ≤ g i) : finiteMean f ≤ finiteMean g :=
  div_le_div_of_nonneg_right (sum_le_sum (fun i _ => h i)) (by positivity)

theorem avg_flip (f : I → J → ℝ) : finiteMean (fun i => finiteMean (f i)) =
    finiteMean (fun j => finiteMean (fun i => f i j)) := by
  unfold finiteMean
  rw [← sum_div,← sum_div,sum_comm,div_right_comm]

theorem avg_add (f g : I → ℝ) : finiteMean (fun i => f i+g i) = finiteMean f+finiteMean g := by
  rw [finiteMean,sum_add_distrib,add_div];rfl

theorem avg_sub (f g : I → ℝ) : finiteMean (fun i => f i-g i) = finiteMean f-finiteMean g := by
  rw [finiteMean,sum_sub_distrib,sub_div];rfl

theorem avg_scale (a : ℝ) (f : I → ℝ) : finiteMean (fun i => a*f i) = a*finiteMean f := by
  rw [finiteMean,← mul_sum,mul_div_assoc];rfl

theorem avg_scale' (a : ℝ) (f : I → ℝ) : finiteMean (fun i => f i*a) = finiteMean f*a := by
  rw [finiteMean,← sum_mul,← div_mul_eq_mul_div];rfl

theorem avg_product (f : I → J → ℝ) :
    finiteMean (fun j => (finiteMean (fun i => f i j))^2) =
      finiteMean (fun i => finiteMean (fun k => finiteMean (fun j => f i j*f k j))) := by
  simp_rw [sq,← avg_scale' _ (fun i => f i _)]
  rw [avg_flip]
  refine congrArg finiteMean (funext fun i => ?_)
  simp_rw [← avg_scale]
  exact avg_flip _

theorem avg_const [Nonempty I] (a : ℝ) : finiteMean (fun _ : I => a) = a := by
  rw [finiteMean,sum_const,card_univ,nsmul_eq_mul,mul_comm,mul_div_cancel_right₀ _ (by positivity)]

set_option maxHeartbeats 1000000 in
theorem transfer [Nonempty I] [Nonempty J] (event : J → ℝ) (f u : I → J → ℝ)
    {d c ε : ℝ} (ep : 0 < ε) (budget : c+2*d ≤ ε^2)
    (indicator : ∀ j, event j^2 = event j) (supp : ∀ i j, event j*f i j = f i j)
    (dom : ∀ i j, f i j ≤ u i j) (first : ∀ i, finiteMean event-d ≤ finiteMean (f i))
    (second : ∀ i, finiteMean (fun k => finiteMean (fun j => f i j*f k j)) ≤ finiteMean event+c)
    (test : J → ℝ) (unit : ∀ j, 0 ≤ test j ∧ test j ≤ 1) :
    finiteMean (fun j => event j*test j) ≤ ε+finiteMean (fun i => finiteMean (fun j => u i j*test j)) := by
  let F (j : J) := finiteMean (fun i => f i j)
  have lo : finiteMean event-d ≤ finiteMean F :=
    (avg_const (I:=I) _).symm.le.trans ((avg_mono first).trans_eq (avg_flip f))
  have hi : finiteMean (fun j => (F j)^2) ≤ finiteMean event+c := by
    rw [show finiteMean (fun j => (F j)^2) = _ from avg_product f]
    exact (avg_mono second).trans_eq (avg_const _)
  have v : finiteMean (fun j => (event j-F j)^2) ≤ ε^2 := by
    have e (j : J) : (event j-F j)^2 = event j - 2*F j + (F j)^2 := by
      have r : event j*F j = F j := by unfold F;rw [← avg_scale];simp_rw [supp]
      nlinarith only [r,indicator j]
    simp_rw [e]
    rw [avg_add,avg_sub,avg_scale]
    linarith only [lo,hi,budget]
  let W (j : J) := finiteMean (fun i => u i j*test j)
  have cmp (j : J) :
      2*ε*(event j*test j) ≤ (event j-F j)^2+ε^2+2*ε*W j := by
    have t : F j*test j ≤ W j := by
      unfold W F
      rw [← avg_scale']
      exact avg_mono fun i => mul_le_mul_of_nonneg_right (dom i j) (unit j).1
    have bound := mul_le_mul_of_nonneg_left (pow_le_one₀ (unit j).1 (unit j).2 (n:=2)) (sq_nonneg ε)
    nlinarith only [sq_nonneg (event j-F j-ε*test j),mul_le_mul_of_nonneg_left t ep.le,bound]
  have e := avg_mono cmp
  rw [avg_scale,avg_add,avg_add,avg_scale,avg_const] at e
  rw [avg_flip (fun i j => u i j*test j)]
  apply (mul_le_mul_iff_right₀ (by positivity : (0:ℝ) < 2*ε)).mp
  linarith only [v,e]

#print axioms transfer
end CountGate

end Response.Zigzag.Replica.FibreRepair
