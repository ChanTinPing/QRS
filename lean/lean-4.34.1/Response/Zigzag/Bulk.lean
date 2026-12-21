module

public import Response.Zigzag.Scale
public import Response.Zigzag.Factor
@[expose] public section
open Real Filter
open scoped Topology
noncomputable section
namespace Response.Zigzag

def bulk (n : ℕ) :=
  (cap n:ℝ) * log n - cap n * log (cap n) + cap n - ((cap n).choose 2 : ℝ) * log 2

theorem phase_id {n : ℕ} (ha : 0 ≤ alphaZero n) : phase n = alphaZero n - cap n := by
  rw [phase,Int.fract,cap,natCast_floor_eq_intCast_floor ha]

theorem bulk_id {n : ℕ} (hn : 1 < n) (hj : 1 ≤ cap n) (ha : 0 ≤ alphaZero n)
    (hs : 0 < scale n) :
    bulk n / log n - phase n =
    ((cap n:ℝ)/scale n - 1)*phase n - (cap n:ℝ)/log n * log ((cap n:ℝ)/scale n) := by
  have h := base_pos
  have hl : 0 < log n := log_pos (by exact_mod_cast hn)
  have hj' : (0:ℝ) < cap n := by exact_mod_cast hj
  rw [bulk,Nat.cast_choose_two,log_div hj'.ne' hs.ne',phase_id ha,alpha_id hn]
  rw [← scale_id n]
  field_simp
  ring

theorem bulk_error {n : ℕ} (hn : 1 < n) (hj : 1 ≤ cap n) (hn' : cap n < n) :
    (cap n:ℝ)/log n * log (1-(cap n:ℝ)/n) - (1+log (cap n))/log n ≤
       theta n - bulk n/log n ∧ theta n - bulk n/log n ≤ 0 := by
  have h2 := choose_error hj hn'
  have h : 0 < log n := log_pos (by exact_mod_cast hn)
  have hc : 0 < (n.choose (cap n):ℝ) := by exact_mod_cast Nat.choose_pos hn'.le
  have ha : 0 < (n:ℝ) := by positivity
  have hb : 0 < (n:ℝ)-cap n := sub_pos.mpr (by exact_mod_cast hn')
  have he : log (1-(cap n:ℝ)/n) = log ((n:ℝ)-cap n) - log n := by
    rw [← log_div hb.ne' ha.ne',sub_div,div_self ha.ne']
  rw [he,theta,expected,log_div hc.ne' (by positivity),log_pow,bulk,
    ← sub_div,div_mul_eq_mul_div,← sub_div]
  constructor
  · apply (div_le_div_iff_of_pos_right h).mpr; linarith
  apply div_nonpos_of_nonpos_of_nonneg _ h.le
  linarith
end Response.Zigzag
