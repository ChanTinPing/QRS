module

public import ERPoolGeometry
public import ERPoolIID
@[expose] public section

/-! For every fixed cutoff and length, the cost of the empirical
transition matrix differs from the independent one by at most
a constant times the square root of the number of macros. -/
noncomputable section
namespace Response.ERLower.Macro
open Filter Finset Real Response.ER Response.ER.Profile Response.ER.Probe PortPool
open scoped Classical Topology

variable {d : ℝ} {k l : ℕ} {A : Type} [Fintype A] {R : Type} [Fintype R]
    (hd : 0 < d) (κ : Z l → Probe.Law (Tape l A k))
    (rev : A → A) (v : ℕ → Mark A k → ℝ)

def centered :=
  ∀ s n, avg (joint hd κ) (rowValue rev v s n) = 0

def noise : ℕ → ℝ
  | 0 => 0
  | n+1 => (Fintype.card A:ℝ) * (∑ s, √(avg (joint hd κ)
      (fun x => (rowValue rev v s n x)^2))) + l * noise n

theorem error_mean (h : centered hd κ rev v) (req : Probe.Law R) (i n : ℕ) :
    withDraws hd κ req i (fun z p => matrixError z p.1 rev v n) ≤
      √(N d l i:ℝ) * noise hd κ rev v n := by
  induction n with
  | zero => simp [withDraws,matrixError,totalError,noise]
  | succ n ih =>
    have est (s : Mark A k) := draws_abs hd κ req (rowValue rev v s n) (h s n) i
    unfold withDraws at *
    unfold matrixError at ih ⊢
    simp only [totalError,PortPool.discrepancy,row_sum,Probe.add,Probe.scale,avg_finset_sum']
    refine (add_le_add (mul_le_mul_of_nonneg_left (sum_le_sum (s:=univ) (fun s _ => est s))
      (Nat.cast_nonneg (Fintype.card A))) (mul_le_mul_of_nonneg_left ih
        (Nat.cast_nonneg l))).trans_eq ?_
    rw [← mul_sum,noise]
    ring

set_option maxHeartbeats 600000 in
theorem independent_mean (hr : Function.Involutive rev) (start : ∀ s, v 0 s = 1)
    (h : centered hd κ rev v) (req : Probe.Law R) (i n : ℕ) :
    withDraws hd κ req i (fun z p => independent (names z)
      (fun x => (tapeRead p.1 x).incoming) (tapeTag p.1) rev n) ≤
      ((N d l i:ℝ) * avg (joint hd κ) (rootValue v n) +
        √(N d l i:ℝ) * noise hd κ rev v n) / M d l i := by
  unfold withDraws
  refine (Probe.mono (tensor (q hd l i)) fun z => Probe.mono (draws κ req z) fun p =>
    matrix_independent z p.1 rev v hr start n).trans ?_
  have eq {Y : Type} [Fintype Y] (q₀ : Probe.Law Y) (f : Y → ℝ) :
      avg q₀ (fun y => f y / M d l i) = avg q₀ f / M d l i := by
    simp only [avg,← mul_div_assoc,← sum_div]
  simp only [eq,Probe.add]
  exact div_le_div_of_nonneg_right
    (add_le_add (draws_sum hd κ req (rootValue v n) i).le (error_mean hd κ rev v h req i n))
    (Nat.cast_nonneg _)

include hd in
theorem count_top (l : ℕ) : Tendsto (N d l) atTop atTop := by
  have ht : Tendsto host atTop atTop :=
    tendsto_atTop.2 fun n => (eventually_ge_atTop n).mono fun i hi => by unfold host; omega
  have large : Tendsto (fun i => (host i:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp ht
  have hb : 0 < (B l:ℝ) := by exact_mod_cast B_pos l
  exact tendsto_nat_floor_atTop.comp ((large.atTop_mul_const hd).atTop_div_const (by positivity))

include hd in
theorem mean_limit (l : ℕ) (f c : ℝ) :
    Tendsto (fun i => ((N d l i:ℝ) * f + √(N d l i:ℝ) * c) / M d l i)
      atTop (𝓝 (f/B l)) := by
  have t := ((Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp
    (count_top hd l))).inv_tendsto_atTop.mul_const c).const_add f
  rw [zero_mul,add_zero] at t
  refine (t.div_const (B l:ℝ)).congr' ?_
  filter_upwards [(count_top hd l).eventually (eventually_gt_atTop 0)] with i hi
  have hn : 0 < (N d l i:ℝ) := by exact_mod_cast hi
  dsimp only [Function.comp_apply,M,Pi.inv_apply]
  rw [Nat.cast_mul,← div_div]
  congr 1
  have hs : √(N d l i:ℝ) * √(N d l i:ℝ) = N d l i := Real.mul_self_sqrt hn.le
  rw [eq_div_iff hn.ne',add_mul,mul_comm f,mul_comm _ (N d l i:ℝ),← mul_assoc]
  congr 1
  rw [show (N d l i:ℝ) * (√(N d l i:ℝ))⁻¹ = √(N d l i:ℝ) by
    rw [← div_eq_mul_inv,div_eq_iff (Real.sqrt_pos.mpr hn).ne',hs]]

#print axioms independent_mean
#print axioms mean_limit
end Response.ERLower.Macro
