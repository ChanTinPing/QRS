module

public import Response.Overlap.FeeIdentity
public import Response.Overlap.RowBound
public import Response.ER.Compact
@[expose] public section
open Real Finset
noncomputable section
namespace Response.Overlap.Shift
open Response.ER (poissonMass mass_total)
variable {I : Type} [Fintype I] {x : I → ℝ} {k d a : ℝ} {y : ℕ → I → ℝ}

structure Rows (k d : ℝ) (y : ℕ → I → ℝ) (x : I → ℝ) : Prop where
  row : ∀ j, Row k (y j)
  average : Row k x
  mix : ∀ i, HasSum (fun j => poissonMass d j * ((j:ℝ)/d*y j i)) (x i)

def averageCost (k d : ℝ) (y : ℕ → I → ℝ) :=
  ∑' j, poissonMass d j * rel k (y j)

theorem Rows.entropy_sum (h : Rows k d y x) (hk : 0 < k) (hd : 0 ≤ d) :
    HasSum (fun j => poissonMass d j * rel k (y j)) (averageCost k d y) := by
  apply Summable.hasSum
  apply Summable.of_nonneg_of_le _ _ ((mass_total hd).mul_right (log k)).summable
  · exact fun j => mul_nonneg (by unfold poissonMass; positivity) ((h.row j).nonneg hk)
  exact fun j => mul_le_mul_of_nonneg_left (cap_entropy (h.row j) hk)
    (by unfold poissonMass; positivity)

theorem pgf (hd : 0 ≤ d) (t : ℝ) :
    HasSum (fun j => poissonMass d j * exp (j/d*t)) (adjust d t) := by
  have hh := (mass_total (mul_nonneg hd (exp_pos (t/d)).le)).mul_left (adjust d t)
  rw [mul_one] at hh
  apply hh.congr_fun
  intro j
  have he : exp (j/d*t) = exp (t/d)^j := by rw [← exp_natCast_mul]; congr 1; ring
  have hv : adjust d t * exp (-(d*exp (t/d))) = exp (-d) := by
    unfold adjust; rw [← exp_add]; congr 1; ring
  rw [poissonMass,poissonMass,he,mul_pow,← hv]
  ring

theorem Rows.test_sum (h : Rows k d y x) (hk : 0 < k) (hd : 0 ≤ d) (ha : 0 < a)
    (t : I → ℝ) :
    log (k*a)+1 + ∑ i, x i*t i - ∑ i, a*adjust d (t i) ≤ averageCost k d y := by
  have h1 := (mass_total hd).mul_right (log (k*a)+1)
  rw [one_mul] at h1
  have h2 := hasSum_sum (s := univ) (fun i _ => (h.mix i).mul_right (t i))
  have h3 := hasSum_sum (s := univ) (fun i _ => (pgf hd (t i)).mul_left a)
  apply hasSum_le _ ((h1.add h2).sub h3) (h.entropy_sum hk hd)
  intro j
  have hv := mul_le_mul_of_nonneg_left (at_degree (h.row j) hk ha t (j/d))
    (by unfold poissonMass; positivity : 0 ≤ poissonMass d j)
  simp only [mul_sub,mul_add,mul_sum] at hv
  simp only [mul_assoc,mul_left_comm,mul_comm] at hv ⊢
  linarith

theorem Rows.fee (h : Rows k d y x) (hk : 0 < k) (hd : 0 ≤ d) (ha : 0 < a) (T : ℝ) :
    rel k x - ∑ i, a * Shift.fee T d (x i/a) ≤ averageCost k d y := by
  rw [raw T d h.average hk ha]
  exact h.test_sum hk hd ha _
end Response.Overlap.Shift
