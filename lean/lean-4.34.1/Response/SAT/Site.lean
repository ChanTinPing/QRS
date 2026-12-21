module

public import Response.SAT.Arm
@[expose] public section
open MeasureTheory Real
noncomputable section
namespace Response.SAT
open ER (Law UnitInterval wild)

def W (a b : ℝ) := a + b - a*b
def force (a b : ℝ) := (1-a)*b
def update (a b : ℝ) := force a b / W a b
def clause (x y z : ℝ) := 1 - x*y*z

theorem balance (a b : ℝ) : W a b = a + force a b := by unfold W force; ring

theorem W_pos {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hu : b ≤ 1) : 0 < W a b := by
  rcases hb.eq_or_lt with h|h
  · rw [← h,W]; simpa
  unfold W
  linarith [mul_le_of_le_one_right ha.le hu]

theorem cancel {a b : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : 0 ≤ b) :
    W a b * update a b = force a b := by
  have hf : 0 ≤ force a b := mul_nonneg (sub_nonneg.mpr ha.2) hb
  by_cases h : W a b = 0
  · rw [h,zero_mul]
    linarith [balance a b,ha.1]
  exact mul_div_cancel₀ _ h

theorem at_port {a b : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : 0 ≤ b) (y z : ℝ) :
    W a (b * (1-y*z)) = W a b * clause (update a b) y z := by
  unfold clause
  conv_rhs => rw [mul_sub,mul_one,← mul_assoc,← mul_assoc,cancel ha hb]
  unfold W force
  ring

variable {j k : ℕ}
abbrev Site (j k : ℕ) := (Fin j → Input) × (Fin k → Input)
def experiment (P Q : Fin j → Law) (R S : Fin k → Law) :=
  (armLaw P Q).prod (armLaw R S)

instance experiment_prob (P Q : Fin j → Law) (R S : Fin k → Law) :
    IsProbabilityMeasure (experiment P Q R S) := by unfold experiment; infer_instance

def weight (p : Site j k) := W (arm p.1) (arm p.2)
def out (p : Site j k) := update (arm p.1) (arm p.2)

theorem force_mean (P Q : Fin j → Law) (R S : Fin k → Law) :
    (∫ p, force (arm p.1) (arm p.2) ∂experiment P Q R S) =
      force (base P Q) (base R S) := by
  have h := arm_cts.integrable_of_hasCompactSupport (μ := armLaw P Q)
    (HasCompactSupport.of_compactSpace _)
  unfold force experiment
  rw [integral_prod_mul (fun u => 1-arm u) (fun v => arm v),
    integral_sub (integrable_const _) h, arm_mean,arm_mean]
  simp

theorem W_mean (P Q : Fin j → Law) (R S : Fin k → Law) :
    (∫ p, weight p ∂experiment P Q R S) = W (base P Q) (base R S) := by
  have ha : Continuous (fun p : Site j k => arm p.1) := arm_cts.comp continuous_fst
  have hb : Continuous (fun p : Site j k => force (arm p.1) (arm p.2)) :=
    (continuous_const.sub ha).mul (arm_cts.comp continuous_snd)
  simp only [weight,balance]
  rw [integral_add (ha.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hb.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),force_mean]
  congr 1
  unfold experiment
  simpa [arm_mean] using (integral_prod_mul (μ := armLaw P Q) (ν := armLaw R S)
    (fun u => arm u) (fun _ => (1:ℝ)))

theorem calibrated (P Q : Fin j → Law) (R S : Fin k → Law)
    (h : 0 < W (base P Q) (base R S)) :
    (∫ p, weight p / W (base P Q) (base R S) ∂experiment P Q R S) = 1 ∧
    (∫ p, weight p / W (base P Q) (base R S) * out p ∂experiment P Q R S) =
       update (base P Q) (base R S) := by
  constructor
  · rw [integral_div,W_mean,div_self h.ne']
  simp only [weight,out,div_mul_eq_mul_div,cancel (arm_mem _) (arm_mem _).1]
  rw [integral_div,force_mean,update]
end Response.SAT
#print axioms Response.SAT.calibrated
