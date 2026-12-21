module

public import Response.SATModel.Thinning
@[expose] public section

/-!
# Two-sided stationary comparison

A first-order expansion with an explicit quadratic error. On the release
interval this gives strictly positive secants directly, without invoking
a differentiability theorem for curves of probability measures.
-/
noncomputable section
namespace Response.SATModel.Field
open MeasureTheory Real Filter Upper
open ER (Law)
open scoped RealInnerProductSpace

variable {P Q : Law} {d e : ℝ}

def score (d : ℝ) (P : Law) := ledger d (warning P) - 4*d/3 * edgePrice P

theorem score_trial {a : ℝ} (hp : SAT.Regular P) (ha : 0 ≤ a) :
    score (3*a/2) P = trial a P := by
  rw [score,trial,vertex_integral hp (by positivity),ledger,fullField,arm_warning]
  unfold site
  ring

theorem edge_pair (hp : SAT.Regular P) : ⟪vector P,spectrum (warning P)⟫ = edgePrice P := by
  refine (coord_inner _ _).unique ((edge_sum hp).congr_fun (fun n => ?_))
  rw [warning_coord hp,vector_coord hp]
  ring

theorem edge_bounds (hp : P ∈ Box) : 0.07 ≤ edgePrice P ∧ edgePrice P ≤ 5 := by
  have h := edge_sum hp.2.1
  constructor
  · apply le_trans _ (h.tsum_eq ▸ h.summable.le_tsum 0
      (fun i _ => div_nonneg (pow_nonneg (moment_mem P _).1 _) (by positivity)))
    have hu := pow_le_pow_left₀ (show (0:ℝ) ≤ 0.429 by norm_num) (grid_first hp).le 3
    norm_num at hu ⊢
    linarith
  · have hs := moment_summable hp.2.1
    have hg := (hasSum_nat_add_iff' 1 (f := moment P)).2 hs.hasSum
    have hk := hs.tsum_le_of_sum_range_le (power_budget.mpr hp.2)
    apply le_trans _ (show (∑' j,moment P j) - ∑ j ∈ Finset.range 1,moment P j ≤ 5 by
      rw [Finset.sum_range_one,moment_zero]; linarith)
    refine hasSum_le (fun i => ?_) h hg
    have hm := moment_mem P (i+1)
    exact (div_le_self (pow_nonneg hm.1 _) (by simp)).trans
      (pow_le_of_le_one hm.1 hm.2 (by decide))

def bill3 (P Q : Law) := edgePrice P + 2*edgePrice Q - 3*⟪vector P,spectrum (warning Q)⟫

def cubic (a b : ℝ) := (a-b)^2*(a+2*b)

theorem bill_series (hp : SAT.Regular P) (hq : SAT.Regular Q) :
    HasSum (fun n : ℕ => cubic (moment P (n+1)) (moment Q (n+1)) / ((n:ℝ)+1)) (bill3 P Q) := by
  refine (((edge_sum hp).add ((edge_sum hq).mul_left 2)).sub
    ((coord_inner (vector P) (spectrum (warning Q))).mul_left 3)).congr_fun ?_
  intro n
  rw [warning_coord hq,vector_coord hp,vector_coord hq,cubic]
  ring

theorem bill_small (hp : P ∈ Box) (hq : Q ∈ Box) :
    bill3 P Q ≤ 3*gridWeight.size (vector P - vector Q)^2 := by
  refine hasSum_le (fun i => ?_) (bill_series hp.2.1 hq.2.1)
    ((weighted_sum gridWeight _).mul_left 3)
  rw [coord_sub,← vector_coord hp.2.1,← vector_coord hq.2.1,cubic]
  have he : coord (vector P) i + 2*coord (vector Q) i ≤ 3*gridWeight i := by
    linarith only [(grid_under hp i).2,(grid_under hq i).2]
  rw [← mul_assoc 3,← mul_div_assoc,mul_comm (3*_)]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he (sq_nonneg _)) (by positivity)

theorem steady_tangent (hp : P ∈ Box) (hq : Q ∈ Box) (hd : d ∈ Band) (he : e ∈ Band)
    (h : SAT.scalar d P = P) :
    (2/3)*(e-d)*edgePrice P - (2*e/3)*bill3 P Q ≤ score e Q - score d P := by
  have ht := rate_tangent hd he (alive_warning hp.2.1) (alive_warning hq.2.1)
  rw [state,update_warning,h,inner_sub_right,real_inner_smul_right,real_inner_smul_right,
    edge_pair hp.2.1] at ht
  unfold bill3 score
  linarith only [ht]

theorem steady_slope (hp : P ∈ Box) (hq : Q ∈ Box) (hd : d ∈ Band) (he : e ∈ Band)
    (hs : Screen d) (hx : SAT.scalar d P = P) (hy : SAT.scalar e Q = Q) :
    (2/3)*(e-d)*edgePrice P - 10000*(e-d)^2 ≤ score e Q - score d P ∧
    score e Q - score d P ≤ (2/3)*(e-d)*edgePrice Q + 10000*(e-d)^2 := by
  have hv := steady_motion hd he hs hp hq hx hy
  have hu := pow_le_pow_left₀ (gridWeight.size_nonneg _) hv 2
  rw [mul_pow,sq_abs] at hu
  have hw := mul_le_mul_of_nonneg_left (bill_small hp hq)
    (show 0 ≤ 2*e/3 from by have := pad_pos he; positivity)
  rw [gridWeight.size_sub (vector P)] at hw
  have hz := mul_le_mul_of_nonneg_left (bill_small hq hp)
    (show 0 ≤ 2*d/3 from by have := pad_pos hd; positivity)
  have hn := sq_nonneg (gridWeight.size (vector Q - vector P))
  constructor
  · linarith only [steady_tangent hp hq hd he hx,hw,hu,mul_le_mul_of_nonneg_right he.2 hn,
      sq_nonneg (e-d)]
  · linarith only [steady_tangent hq hp he hd hy,hz,hu,mul_le_mul_of_nonneg_right hd.2 hn,
      sq_nonneg (e-d)]

theorem steady_gap (hp : P ∈ Box) (hq : Q ∈ Box) (hd : d ∈ Band) (he : e ∈ Band)
    (hs : Screen d) (hx : SAT.scalar d P = P) (hy : SAT.scalar e Q = Q)
    (hle : d ≤ e) (hh : e-d ≤ 0.000001) :
    0.03*(e-d) ≤ score e Q - score d P ∧ score e Q - score d P ≤ 4*(e-d) := by
  obtain ⟨hl,hu⟩ := steady_slope hp hq hd he hs hx hy
  have hn := sub_nonneg.mpr hle
  have hf := mul_le_mul_of_nonneg_right hh hn
  constructor
  · linarith only [hn,hf,hl,mul_le_mul_of_nonneg_left (edge_bounds hp).1 hn]
  · linarith only [hn,hf,hu,mul_le_mul_of_nonneg_left (edge_bounds hq).2 hn]

#print axioms steady_gap
end Response.SATModel.Field
