module

public import SATTaggedEndpoint
public import SATTaggedInterp
@[expose] public section

/-! Positive representation of interpolated moments by two independent
ordinary clouds; the weight is A B², not a probability kernel. -/
noncomputable section
namespace Response.SATSign.Tagged
open MeasureTheory Set Real
open Response.SAT
open Response.ER (UnitInterval Law)

def age (d : ℝ) (P : ChannelLaw) (k : ℕ) : ℝ := d * (mixed P (k+1) 0-1)
def armWt (x : Input × Input) : ℝ := x.1.2.val*x.2.2.val^2
def armVal (x : Input × Input) : ℝ := x.1.2.val*x.2.2.val

theorem bg_cloud {d t : ℝ} (P : ChannelLaw) (hd : 0 ≤ d) (ht : t ∈ Icc (0:ℝ) 1) (k : ℕ) :
    bg (age d P) t k =
      ∫ x, armWt x * armVal x^k ∂coupled (highWeightedPoisson ((1-t)*d) P)
        (highWeightedPoisson (t*d) P) := by
  let L := highWeightedPoisson ((1-t)*d) P
  let R := highWeightedPoisson (t*d) P
  have hLR : bg (age d P) t k = mixed L (k+1) 0 * mixed R (k+2) 0 := by
    unfold L R bg age
    rw [mixed_pois (mul_nonneg (sub_nonneg.2 ht.2) hd),mixed_pois (mul_nonneg ht.1 hd),
      ← Real.exp_add]
    congr 1
    ring
  rw [hLR]
  unfold mixed
  rw [← integral_prod_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [mono,armWt,armVal,pow_zero,mul_one,mul_pow,pow_add,pow_one]
  ring

theorem bg_moment {d t : ℝ} (P : ChannelLaw) (hd : 0 ≤ d) (ht : t ∈ Icc (0:ℝ) 1) (n k : ℕ) :
    diff 1 (bg (age d P) t) n k =
      ∫ x, armWt x * armVal x^k * (1-armVal x)^n ∂coupled (highWeightedPoisson ((1-t)*d) P)
        (highWeightedPoisson (t*d) P) := by
  induction n generalizing k with
  | zero => simpa only [diff,pow_zero,mul_one] using bg_cloud P hd ht k
  | succ n ih =>
    rw [diff,one_mul,ih k,ih (k+1)]
    have hc (i : ℕ) : Continuous (fun x => armWt x * armVal x^i * (1-armVal x)^n) := by
      unfold armWt armVal
      fun_prop
    rw [← integral_sub (compact_int (hc k)) (compact_int (hc (k+1)))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    rw [pow_succ,pow_succ]
    ring

theorem bg_lift {d : ℝ} (P : ChannelLaw) (hd : 0 ≤ d) {u : ℝ} (hu : 0 ≤ u)
    (h1 : u * diff 1 (sec (age d P)) 1 0 ≤ diff 1 (sec (age d P)) 2 0) (j : ℕ) :
    diff 1 (sec (age d P)) 1 0 * u^j ≤ diff 1 (sec (age d P)) (j+1) 0 := by
  refine sec_lift hu h1 ?_ j
  intro t ht n
  let W := coupled (highWeightedPoisson ((1-t)*d) P) (highWeightedPoisson (t*d) P)
  have hi (k : ℕ) : Integrable (fun x => armWt x * (1-armVal x)^k) W :=
    compact_int (by unfold armWt armVal; fun_prop)
  have h (x : Input × Input) : u^n * (armWt x * (1-armVal x)^2-u * (armWt x * (1-armVal x)^1)) ≤
      armWt x * (1-armVal x)^(n+2)-u * (armWt x * (1-armVal x)^(n+1)) := by
    have hw : 0 ≤ armWt x := mul_nonneg x.1.2.property.1 (sq_nonneg _)
    have hz : 0 ≤ 1-armVal x :=
      sub_nonneg.2 ((mul_le_of_le_one_right x.1.2.property.1 x.2.2.property.2).trans x.1.2.property.2)
    simp only [pow_one]
    linarith only [mul_le_mul_of_nonneg_left (scalar_tag hz hu n) hw]
  have H := integral_mono (((hi 2).sub ((hi 1).const_mul u)).const_mul (u^n))
    ((hi (n+2)).sub ((hi (n+1)).const_mul u)) h
  simp only [Pi.sub_apply] at H
  rw [integral_const_mul,integral_sub (hi 2) ((hi 1).const_mul u),integral_const_mul,
      integral_sub (hi (n+2)) ((hi (n+1)).const_mul u), integral_const_mul] at H
  simpa only [bg_moment P hd ht,pow_zero,mul_one] using H

#print axioms bg_lift
end Response.SATSign.Tagged
