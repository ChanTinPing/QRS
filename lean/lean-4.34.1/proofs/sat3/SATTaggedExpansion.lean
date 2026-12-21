module

public import SATTaggedAges
@[expose] public section

/-! Exact tagged expansion and the positive lower bound. -/
noncomputable section
namespace Response.SATSign.Tagged
open MeasureTheory Set Real
open Response.SAT
open Response.ER (UnitInterval Law)

def full (d : ℝ) (P : ChannelLaw) (k : ℕ) : ℝ := exp (age d P k)

def readTag (d : ℝ) (P : ChannelLaw) (n k : ℕ) (x : Input) : ℝ :=
  d*(x.2.val^(k+1)-x.2.val^(k+2))*diff x.2.val (sec (age d P)) n k

theorem readTag_cont (d : ℝ) (P : ChannelLaw) (n k : ℕ) : Continuous (readTag d P n k) :=
  (continuous_const.mul (((continuous_subtypeVal.comp continuous_snd).pow _).sub
    ((continuous_subtypeVal.comp continuous_snd).pow _))).mul
    ((diff_cont _ _ _).comp (continuous_subtypeVal.comp continuous_snd))

theorem readTag_eq (d : ℝ) (P : ChannelLaw) (n k : ℕ) :
    (∫ x, readTag d P n k x ∂P.toMeasure) = diff 1 (full d P) (n+1) k := by
  induction n generalizing k with
  | zero =>
    simp only [readTag,diff,one_mul]
    rw [integral_mul_const,integral_const_mul,integral_sub
      (compact_int (by fun_prop)) (compact_int (by fun_prop))]
    have h (i : ℕ) : mixed P i 0 = ∫ x, x.2.val^i ∂P.toMeasure := by simp [mixed,mono]
    rw [← h,← h,mul_comm,show d*(mixed P (k+1) 0-mixed P (k+2) 0) =
      age d P k - age d P (k+1) by unfold age; ring]
    exact sec_diff _ _
  | succ n ih =>
    have he (x : Input) : readTag d P (n+1) k x = readTag d P n k x - readTag d P n (k+1) x := by
      unfold readTag
      rw [diff, pow_succ x.2.val (k+2), pow_succ x.2.val (k+1)]
      ring
    simp only [he]
    rw [integral_sub (compact_int (readTag_cont _ _ _ _)) (compact_int (readTag_cont _ _ _ _)),
      ih k, ih (k+1)]
    conv_rhs => rw [diff, one_mul]

theorem full_eq {d : ℝ} (hd : 0 ≤ d) (P : ChannelLaw) (n k : ℕ) :
    diff 1 (full d P) n k =
      ∫ x, x.2.val^(k+1)*(1-x.2.val)^n ∂(highWeightedPoisson d P).toMeasure := by
  induction n generalizing k with
  | zero =>
    have h := mixed_pois hd P (k+1) 0
    simpa only [full,age,diff,mixed,mono,pow_zero,mul_one] using h.symm
  | succ n ih =>
    rw [diff,one_mul,ih k,ih (k+1),← integral_sub (compact_int (by fun_prop))
      (compact_int (by fun_prop))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    rw [pow_succ x.2.val (k+1),pow_succ (1-x.2.val) n]
    ring

theorem warning_lower {d : ℝ} (hd : 0 ≤ d) (P : ChannelLaw) {u : ℝ} (hu : 0 < u)
    (h1 : u * diff 1 (sec (age d P)) 1 0 ≤ diff 1 (sec (age d P)) 2 0) (n : ℕ) :
    let I := sec (age d P)
    (∫ x, d*x.2.val*(1-x.2.val)*(I 0*(1-x.2.val)^n +
      diff 1 I 1 0 / u * ((1-x.2.val+x.2.val*u)^n-(1-x.2.val)^n)) ∂P.toMeasure) ≤
      ∫ x, x.2.val*(1-x.2.val)^(n+1) ∂(highWeightedPoisson d P).toMeasure := by
  have h := (readTag_eq d P n 0).trans (full_eq hd P (n+1) 0)
  simp only [zero_add,pow_one] at h
  refine le_trans (b := ∫ x, readTag d P n 0 x ∂P.toMeasure) ?_ h.le
  apply integral_mono (compact_int (by fun_prop)) (compact_int (readTag_cont _ _ _ _))
  intro x
  have ht := diff_tagged x.2.property hu (sec (age d P)) (bg_lift P hd hu.le h1) n
  have hw := mul_nonneg (mul_nonneg hd x.2.property.1) (sub_nonneg.2 x.2.property.2)
  unfold readTag
  linarith only [mul_le_mul_of_nonneg_left ht hw]

#print axioms warning_lower
end Response.SATSign.Tagged
