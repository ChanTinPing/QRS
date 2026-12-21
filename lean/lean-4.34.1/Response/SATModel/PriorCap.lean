module

public import Response.SATModel.Selection
public import Mathlib.Analysis.Complex.ExponentialBounds
@[expose] public section

/-!
# Inverse cap from the stored rational endpoints

A telescoping check over 71 blocks pays all orders from 2 to 1593.
No assumption on missing moments other than monotonicity is made.
-/
noncomputable section
namespace Response.SATModel.Field
open MeasureTheory Finset Real
open ER (Law)
open SATSign (orbitRows orbitLimits orbitScale)
variable {P : Law}

abbrev Row := ℕ × ℤ × ℤ

theorem endpoints (hp : P ∈ Box) {r : Row} (h : r ∈ orbitRows) :
    (r.2.1 : ℝ) ≤ 10000000000 * moment P r.1 ∧
    10000000000 * moment P r.1 ≤ (r.2.2 : ℝ) := by
  rcases r with ⟨i,l,u⟩
  have hg := hp.1 (i, ⟨SATSign.ceilDiv (l * orbitScale) 10000000000,
    u * orbitScale / 10000000000⟩) (List.mem_map_of_mem h)
  simpa only [SATSign.Box.Holds,Int.cast_ofNat] using
    SATSign.orbitLimits_holds_rational (a := l) (b := u) hg

def runs (H : ℕ) : List Row → ℕ
  | [] => H
  | r::_ => r.1

def sortedRuns (H : ℕ) : List Row → Bool
  | [] => true
  | r::xs => decide (r.1 ≤ runs H xs) && sortedRuns H xs

def tabBill (H : ℕ) : List Row → ℤ
  | [] => 0
  | r::xs => ((runs H xs - r.1 : ℕ) : ℤ) * r.2.2^2 + tabBill H xs

theorem runs_le (hp : P ∈ Box) {H : ℕ} {xs : List Row}
    (hr : sortedRuns H xs = true) (hs : ∀ r ∈ xs, r ∈ orbitRows) :
    ∑ i ∈ range H, (moment P i)^2 ≤ (∑ i ∈ range (runs H xs), (moment P i)^2)
      + (tabBill H xs : ℝ)/100000000000000000000 := by
  induction xs with
  | nil => simp [runs,tabBill]
  | cons r xs ih =>
    simp only [sortedRuns,Bool.and_eq_true,decide_eq_true_eq] at hr
    have ih' := ih hr.2 (fun s h => hs s (List.mem_cons_of_mem _ h))
    have hz := (endpoints hp (hs r (List.mem_cons_self))).2
    let m := runs H xs - r.1
    have ht : ∑ i ∈ range m, (moment P (r.1+i))^2 ≤
        (m:ℝ) * ((r.2.2 : ℝ)/10000000000)^2 := by
      rw [← nsmul_eq_mul,← card_range m,← sum_const,card_range]
      refine sum_le_sum fun i _ => pow_le_pow_left₀ (moment_mem _ _).1 ?_ _
      exact (moment_down P (show r.1 ≤ r.1+i by omega)).trans (by linarith)
    have he : (∑ i ∈ range (runs H xs), (moment P i)^2) =
        (∑ i ∈ range r.1, (moment P i)^2) + ∑ i ∈ range m, (moment P (r.1+i))^2 := by
      rw [← sum_range_add (fun i => moment P i ^ 2), Nat.add_sub_of_le hr.1]
    rw [he] at ih'
    simp only [runs,tabBill,Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_natCast]
    change _ ≤ _ + ((m:ℝ)*(r.2.2:ℝ)^2 + _)/_
    linarith only [ih',ht]

set_option maxHeartbeats 800000 in
theorem true_band (hp : P ∈ Box) :
    ∑ j ∈ range 1592, (moment P (j+2))^2 ≤ 0.2 := by
  have h := runs_le hp (H := 1594) (xs := orbitRows.tail)
    (by decide +kernel) (fun _ h => List.mem_of_mem_tail h)
  have he : tabBill 1594 orbitRows.tail ≤ 20000000000000000000 := by decide +kernel
  have h' : (tabBill 1594 orbitRows.tail : ℝ) ≤ 20000000000000000000 := by exact_mod_cast he
  change (∑ i ∈ range (2+1592), (moment P i)^2) ≤ (∑ i ∈ range 2, (moment P i)^2) + _ at h
  rw [sum_range_add] at h
  simp_rw [add_comm 2] at h
  linarith only [h,h']

theorem real_tail (hp : P ∈ Box) : (∑' n, (moment P (n+2))^2) ≤ 0.21 := by
  obtain ⟨hs,ht⟩ := SATSign.true_squared_tail hp.2 1593
  have he := (endpoints hp (r := (1593,521564,559642)) (by decide +kernel)).2
  norm_num at he
  have hn := mul_nonneg (div_nonneg (moment_mem P 1593).1 (show (0:ℝ)≤2 by norm_num))
    (sum_nonneg (s := range 1593) (fun i _ => (moment_mem P (i+1)).1))
  let f := fun n => (moment P (n+2))^2
  have heq : HasSum (fun n => f (n+1592)) (∑' j,(moment P (1593+j+1))^2) := by
    refine hs.hasSum.congr_fun (fun n => ?_)
    simp only [f,show n+1592+2 = 1593+n+1 by omega]
  have hf := (summable_nat_add_iff 1592).mp heq.summable
  have H := ((hasSum_nat_add_iff' 1592 (f:=f)).2 hf.hasSum).unique heq
  change (∑' n, f n) ≤ _
  have hb : ∑ j ∈ range 1592, f j ≤ 0.2 := true_band hp
  linarith only [H,hb,ht,hn,he]

theorem actual_cap {d : ℝ} (hp : P ∈ Box) (hd : 0 ≤ d) (hu : d ≤ 6.401) :
    SAT.Regular (SAT.scalar d P) ∧ invMoment (SAT.scalar d P) ≤ 5 := by
  apply SATSign.scalar_inverse_cap hp.2.1 hd (E := 4) (F := 0) _ (exp_pos _).le (by norm_num)
  have hg := mul_le_mul_of_nonneg_left (real_tail hp) hd
  calc
    _ ≤ exp (log 2 + log 2) := Real.exp_le_exp.mpr (by linarith only [hg,hu,log_two_gt_d9])
    _ = 4 := by rw [exp_add,exp_log (by norm_num)]; norm_num

#print axioms actual_cap
end Response.SATModel.Field
