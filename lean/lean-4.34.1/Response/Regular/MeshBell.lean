module

public import Response.Regular.MeshCell
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
@[expose] public section

open Finset Filter Topology Real MeasureTheory
open scoped Classical
noncomputable section
namespace Response.Regular.Mesh
variable {J : Type} [Fintype J]

def bell (c : ℝ) (x : J → ℝ) := exp (-c * ∑ i, x i ^ 2)

theorem integrable_bell {c : ℝ} (hc : 0 < c) : Integrable (bell (J:=J) c) := by
  have t := Integrable.fintype_prod (ι:=J) (μ:=fun _ => volume) (E:=ℝ)
    (f:=fun _ x => exp (-c*x^2)) (fun _ => integrable_exp_neg_mul_sq hc)
  simp only [← exp_sum,← mul_sum] at t
  exact t

theorem dominate {w c : ℝ} (hw : 0 < w) (small : w ≤ 1) (hc : 0 < c)
    (a x : J → ℝ) :
    bell c (point w a (index w a x)) ≤ exp (c*Fintype.card J) * bell (c/2) x := by
  have e : x ∈ cell w a (index w a x) := (member a hw x _).mpr rfl
  let y := point w a (index w a x)
  have f (i) : x i ^ 2 ≤ 2*y i ^ 2 + 2 := by
    have g : y i ≤ x i ∧ x i < y i + w := e i (Set.mem_univ _)
    have t : (x i - y i)^2 ≤ 1 := by nlinarith [g.1,g.2]
    nlinarith [sq_nonneg (x i - 2*y i)]
  have z := sum_le_sum (s:=univ) (fun i _ => f i)
  rw [sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul] at z
  rw [bell,bell,← exp_add]
  exact exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left z hc.le])

variable {ι : Type*} {l : Filter ι} {w : ι → ℝ}

omit [Fintype J] in
theorem moving (hw : ∀ᶠ i in l, 0 < w i) (small : Tendsto w l (𝓝 0)) (a : ι → J → ℝ)
    (x : J → ℝ) :
    Tendsto (fun i => point (w i) (a i) (index (w i) (a i) x)) l (𝓝 x) := by
  refine tendsto_pi_nhds.mpr fun j => ?_
  have h := tendsto_const_nhds (f:=l) (x:=x j) |>.sub small
  rw [sub_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds ?_ ?_
  · filter_upwards [hw] with i hi
    have e := (member (a i) hi x _).mpr rfl j (Set.mem_univ _)
    exact (sub_le_iff_le_add.mpr e.2.le)
  · filter_upwards [hw] with i hi
    exact ((member (a i) hi x _).mpr rfl j (Set.mem_univ _)).1

end Response.Regular.Mesh
