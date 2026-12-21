module

public import ERFreshAverage
public import Response.SATGraph.Bulk
@[expose] public section

/-! Drop the buffered-prefix conditioning once the experiment has
been extended to arbitrary word and request data. -/
noncomputable section
namespace Response.ERLower
open Finset Response.ER Response.ER.Probe Response.ER.Pins Response.SATGraph
open scoped Classical

variable {X Y : Type} [Fintype X] [Fintype Y]

theorem range_avg (p : Probe.Law X) (q : Probe.Law Y) (f : X → ℝ) (g : Y → ℝ)
    {C : ℝ} (cmp : ∀ x y, f x ≤ g y + C) : avg p f ≤ avg q g + C := by
  have h (x : X) : f x ≤ avg q g + C := by
    have hh := Probe.mono q (cmp x)
    rwa [avg_const,Probe.add,avg_const] at hh
  exact (Probe.mono p h).trans_eq (avg_const _ _)

theorem release_guard (p : Probe.Law X) (P : X → Prop) (h : bad p P < 1)
    (F : X → ℝ) {C : ℝ} (osc : ∀ x y, F x ≤ F y + C) :
    avg (select p P h) (fun x => F x.val) ≤ avg p F + bad p P * C := by
  rw [avg_select h]
  let a := avg (after p (keep P)) F
  have ha (x) : a ≤ F x + C :=
    (Probe.mono (after p (keep P)) (fun y => osc y x)).trans_eq (avg_const _ _)
  have he (x) : a ≤ (keep P).bit x * a + (F x - (keep P).bit x * F x) +
      (if P x then 0 else 1)*C := by
    by_cases hx : P x <;> simp [keep,hx,ha x]
  have sum := Probe.mono p he
  rw [avg_const,Probe.add,Probe.add,SATGraph.avg_sub,← bayes p (keep P) F] at sum
  have eq (g : X → ℝ) : avg p (fun x => g x*C) = avg p g * C := by
    simp only [avg,Finset.sum_mul,mul_assoc]
  have mul : avg p (fun x => (keep P).bit x * a) = prob p (keep P) * a := by
    rw [← bayes p (keep P) (fun _ => a),avg_const]
  rw [mul,eq,← bad_avg] at sum
  unfold a at *
  linarith only [sum]

end Response.ERLower
