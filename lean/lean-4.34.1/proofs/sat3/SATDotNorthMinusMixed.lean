module

public import SATDotNorthMinusSeries
public import SATDotNorthMinusJensen
public import SATDotNorthMinusPrior
public import SATDotNorthArms
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
@[expose] public section

/-! Exactly the same two powers as the finite North rectangle, with
the first two Taylor coefficients cancelled under calibration. -/
noncomputable section
namespace Response.SATSign.Middle.NorthFinite.Perspective
open Response.ER (UnitInterval)
open Response.SAT Response.SATSign.DotMoment
open Response.SATModel.Boundary (prior)
open Response.SATModel.Field (mult_moment)
open Finset Atom MeasureTheory

variable {v : ℝ}

def fi (v : ℝ) (s : ℕ) := coeff (Atom.inner v) v v (-v) s
def po (v : ℝ) (t : ℕ) := coeff (bin v) v v (-v) t
def y (k : ℕ × ℕ) (p : Input) :=
  (p.2.val^(k.1+2) - p.1.val^(k.1+2))*p.1.val^k.2

theorem y_cont (k : ℕ × ℕ) : Continuous (y k) := by unfold y; fun_prop

theorem y_integral {ν : ChannelLaw} (hc : Calibrated prior ν) (k : ℕ × ℕ) :
    (∫ p : Input, y k p ∂(report ν).toMeasure) = jointDefect prior ν k.1 k.2 := by
  have h := report_calibrated hc
  have ho : (∫ p : Input, p.1.val^(k.1+2+k.2) ∂(report ν).toMeasure) =
      gramOldMoment prior (k.1+2+k.2)^2 := by
    rw [(h (fun z => z.val^(k.1+2+k.2)) (by fun_prop)).1]
    change Response.SATModel.moment ρ _ = _
    rw [ρ,mult_moment,pow_two]
    rfl
  have hY (p : Input) : y k p = mono (k.1+2) k.2 p - p.1.val^(k.1+2+k.2) := by
    rw [y,mono,sub_mul,pow_add p.1.val (k.1+2)]
  simp only [hY]
  rw [integral_sub (compact_int (mono_cont _ _)) (compact_int (by fun_prop)),ho]
  change mixed (report ν) _ _ - _ = _
  rw [report,mult_mixed,jointDefect,pow_two,pow_two]

theorem y_unit (k : ℕ × ℕ) (p : Input) : ‖y k p‖ ≤ 1 := by
  have h : |p.2.val^(k.1+2) - p.1.val^(k.1+2)| ≤ 1 := by
    apply abs_le.mpr
    constructor
    · linarith only [pow_le_one₀ p.1.property.1 p.1.property.2 (n:=k.1+2),
        pow_nonneg p.2.property.1 (k.1+2)]
    · exact (sub_le_self _ (pow_nonneg p.1.property.1 _)).trans
        (pow_le_one₀ p.2.property.1 p.2.property.2)
  rw [y,Real.norm_eq_abs,abs_mul,abs_of_nonneg (pow_nonneg p.1.property.1 _)]
  exact (mul_le_of_le_one_right (abs_nonneg _)
    (pow_le_one₀ p.1.property.1 p.1.property.2)).trans h

theorem f_sub (hv : 0 ≤ v ∧ v < 1) (s : ℕ) (p : Input) :
    HasSum (fun r : ℕ => fi v s (r+2)*(p.2.val^(r+2) - p.1.val^(r+2)))
      (v^s*(F v s p.2 - F v s p.1)-fi v s 1*(p.2.val-p.1.val)) := by
  have h := (f_sum hv p.2 s).sub (f_sum hv p.1 s)
  rw [← hasSum_nat_add_iff' 2,sum_range_succ,sum_range_one] at h
  simpa only [fi,mul_sub,pow_zero,pow_one,sub_self,zero_add] using h

def entry (v : ℝ) (s t : ℕ) (k : ℕ × ℕ) := fi v s (k.1+2) * po v t k.2
def limit (v : ℝ) (s t : ℕ) (p : Input) :=
  (v^s*(F v s p.2 - F v s p.1)-fi v s 1*(p.2.val-p.1.val)) * (v^t*price v t p.1)

theorem y_sum (hv : 0 ≤ v ∧ v < 1) (s t : ℕ) (p : Input) :
    HasSum (fun k => entry v s t k * y k p) (limit v s t p) := by
  have h := f_sub hv s p
  have g := price_sum hv p.1 t
  let a (r : ℕ) := fi v s (r+2)*(p.2.val^(r+2) - p.1.val^(r+2))
  let b (l : ℕ) := po v t l * p.1.val^l
  have ha : HasSum a (v^s*(F v s p.2 - F v s p.1)-fi v s 1*(p.2.val-p.1.val)) := h
  have hb : HasSum b (v^t*price v t p.1) := g
  have hab : HasSum (fun k : ℕ × ℕ => a k.1 * b k.2) (limit v s t p) :=
    ha.mul hb (summable_mul_of_summable_norm ha.summable.norm hb.summable.norm)
  have he : (fun k => entry v s t k * y k p) = (fun k : ℕ × ℕ => a k.1 * b k.2) := by
    funext k
    dsimp only [entry,a,b,y]
    ring
  rw [he]
  exact hab

theorem entry_sum (hv : 0 ≤ v ∧ v < 1) (s t : ℕ) :
    Summable (fun k => ‖entry v s t k‖) := by
  let z : UnitInterval := ⟨1,zero_le_one,le_rfl⟩
  have h : Summable (fun r => fi v s r) := by
    simpa only [fi,z,one_pow,mul_one] using (f_sum hv z s).summable
  have g : Summable (fun l => po v t l) := by
    simpa only [po,z,one_pow,mul_one] using (price_sum hv z t).summable
  have h' : Summable (fun r => fi v s (r+2)) := (summable_nat_add_iff 2).mpr h
  exact (summable_mul_of_summable_norm h'.norm g.norm).norm

theorem limit_integral {ν : ChannelLaw} (hc : Calibrated prior ν)
    (hv : 0 ≤ v ∧ v < 1) (s t : ℕ) :
    (∫ p : Input, limit v s t p ∂(report ν).toMeasure) =
      v^(s+t)*gain (report ν) v s t := by
  obtain ⟨hi,he⟩ := cancel (report_calibrated hc) (pc hv t)
  have e (p : Input) : limit v s t p =
      v^(s+t)*((F v s p.2 - F v s p.1)*price v t p.1) -
      (fi v s 1*v^t)*((p.2.val-p.1.val)*price v t p.1) := by
    rw [limit,pow_add]
    ring
  simp only [e]
  rw [integral_sub ((gain_int hv _ _ _).const_mul _) (hi.const_mul _),
    integral_const_mul,integral_const_mul,he,mul_zero,sub_zero]
  rfl

theorem entry_integral {ν : ChannelLaw} (hc : Calibrated prior ν)
    (hv : 0 ≤ v ∧ v < 1) (s t : ℕ) :
    HasSum (fun k : ℕ × ℕ => entry v s t k * jointDefect prior ν k.1 k.2)
      (v^(s+t)*gain (report ν) v s t) := by
  have h := hasSum_integral_of_dominated_convergence (μ:=(report ν).toMeasure)
    (F:= fun k p => entry v s t k * y k p) (f:=limit v s t)
    (fun k _ => ‖entry v s t k‖)
    (fun k => (continuous_const.mul (y_cont k)).aestronglyMeasurable)
    (fun k => .of_forall fun p => by
      rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (y_unit k p))
    (.of_forall fun _ => entry_sum hv s t)
    (integrable_const _)
    (.of_forall fun p => y_sum hv s t p)
  simpa only [integral_const_mul,y_integral hc,limit_integral hc hv] using h

#print axioms entry_integral
end Response.SATSign.Middle.NorthFinite.Perspective
