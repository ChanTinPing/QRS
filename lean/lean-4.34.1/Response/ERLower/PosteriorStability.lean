module

public import Response.ERLower.LowContraction
@[expose] public section

/-! The finite joint-to-posterior stability used in the one-sided ER
report. The comparison posterior on a zero-mass observation is arbitrary. -/
open Finset Real Response.ER Response.ER.Probe
open scoped Classical BigOperators
noncomputable section
namespace Response.ERLower
variable {O X Y : Type} [Fintype O] [Fintype X] [Fintype Y]

def jointL1 (m n : Probe.Law O) (p q : O → Probe.Law X) :=
  ∑ o,∑ x,|m.w o*(p o).w x-n.w o*(q o).w x|

def posteriorL1 (p q : Probe.Law X) :=
  ∑ x,|p.w x-q.w x|

theorem marginal_under_jointL1 (m n : Probe.Law O) (p q : O → Probe.Law X) :
    (∑ o,|m.w o-n.w o|)≤jointL1 m n p q := by
  apply sum_le_sum
  intro o _
  have h : (∑ x,(m.w o*(p o).w x-n.w o*(q o).w x))=m.w o-n.w o := by
    rw [sum_sub_distrib,← mul_sum,← mul_sum,(p o).total,(q o).total]
    ring
  rw [← h]
  exact abs_sum_le_sum_abs _ _

theorem posterior_under_jointL1 (m n : Probe.Law O) (p q : O → Probe.Law X) :
    avg m (fun o => posteriorL1 (p o) (q o))≤2*jointL1 m n p q := by
  have hp (o : O) :
      m.w o*posteriorL1 (p o) (q o)≤
        (∑ x,|m.w o*(p o).w x-n.w o*(q o).w x|)+|m.w o-n.w o| := by
    unfold posteriorL1
    rw [mul_sum]
    have ht (x : X) :
        m.w o*|(p o).w x-(q o).w x|≤
          |m.w o*(p o).w x-n.w o*(q o).w x|+ |m.w o-n.w o| * (q o).w x := by
      have he : m.w o*((p o).w x-(q o).w x) =
        (m.w o*(p o).w x-n.w o*(q o).w x) - (m.w o-n.w o)*(q o).w x := by ring
      have H := abs_sub (m.w o*(p o).w x-n.w o*(q o).w x) ((m.w o-n.w o)*(q o).w x)
      rw [← he,abs_mul,abs_of_nonneg (m.nonneg o),abs_mul,abs_of_nonneg ((q o).nonneg x)] at H
      exact H
    have H := sum_le_sum (s:=univ) (fun x _ => ht x)
    rw [sum_add_distrib,← mul_sum (univ : Finset X) (q o).w (|m.w o-n.w o|),(q o).total,mul_one] at H
    exact H
  have H := sum_le_sum (s:=univ) (fun o _ => hp o)
  rw [sum_add_distrib] at H
  change avg m (fun o => posteriorL1 (p o) (q o))≤jointL1 m n p q+(∑ o,|m.w o-n.w o|) at H
  linarith only [H,marginal_under_jointL1 m n p q]

theorem bounded_reweight_diff (m : Probe.Law X) (f h g : X → ℝ) {B : ℝ}
    (hf : ∀ x,|f x|≤B) :
    |avg m (fun x => h x*f x)-avg m (fun x => g x*f x)| ≤
      B*avg m (fun x => |h x-g x|) := by
  rw [← avg_sub]
  unfold avg
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [mul_sum]
  apply sum_le_sum
  intro x _
  change |m.w x*(h x*f x-g x*f x)|≤B*(m.w x*|h x-g x|)
  rw [← sub_mul,abs_mul,abs_of_nonneg (m.nonneg x),abs_mul]
  nlinarith only [mul_le_mul_of_nonneg_left (hf x)
    (mul_nonneg (m.nonneg x) (abs_nonneg (h x-g x)))]

/-- An input-only weight can be applied after replacing an observation
by any sufficient report. This is a finite algebraic statement and makes
no assertions at a newly zero-mass observation. -/
theorem tilted_sufficient (p : O → Probe.Law X) (q : Y → Probe.Law X) (r : O → Y)
    (hs : ∀ o,p o=q (r o)) (h : X → ℝ) (o : O) (x : X) :
    h x*(p o).w x/avg (p o) h = h x*(q (r o)).w x/avg (q (r o)) h := by rw [hs]

end Response.ERLower

#print axioms Response.ERLower.posterior_under_jointL1
#print axioms Response.ERLower.bounded_reweight_diff
