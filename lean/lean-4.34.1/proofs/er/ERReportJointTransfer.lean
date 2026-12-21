module

public import ERReportStability
public import Response.ERLower.PosteriorStability
@[expose] public section

/-!
Compare two physical histories after a finite joint-L1 transfer (such as a
clipped stock offset). The observation identifies the common addresses.
Both hidden posteriors must come from the respective joint experiments;
the statement does not infer closeness from observation marginals alone.
-/
open scoped Classical BigOperators
open Finset Real MeasureTheory Response.ER Response.ER.Probe Response.SATGraph
noncomputable section
namespace Response.ERLower.ReportFixed

variable {O W I A : Type} [Fintype O] [Fintype W] [Fintype I] [Fintype A]

private theorem push_l1 (p q : Probe.Law W) (word : W → A) :
    posteriorL1 (push p word) (push q word) ≤ posteriorL1 p q := by
  unfold posteriorL1
  have eq (a : A) : (push p word).w a - (push q word).w a =
      ∑ w, (p.w w - q.w w) * (atom (word w)).w a := by
    simp only [push,SATGraph.mix,avg,sub_mul,sum_sub_distrib]
  simp_rw [eq]
  refine (sum_le_sum (fun a (_ : a ∈ (univ : Finset A)) =>
    abs_sum_le_sum_abs (fun w => (p.w w - q.w w) * (atom (word w)).w a) _)).trans_eq ?_
  rw [sum_comm]
  apply sum_congr rfl
  intro w _
  simp only [abs_mul,abs_of_nonneg ((atom (word w)).nonneg _),← mul_sum,Law.total,mul_one]

/-- All addresses are actual visible holes of the chosen observation
(the same chosen address distribution in the two conditional reports). -/
def jointChannel (u : O → Probe.Law I) (p : O → Probe.Law W) (word : O → I → W → A) (o : O) :
    Channel A :=
  ⟨atoms (u o) (fun i => ⟨(push (p o) (word o i)).w,
    (push (p o) (word o i)).nonneg, (push (p o) (word o i)).total⟩), atoms_probability _ _⟩

theorem moment_under_jointL1 (m n : Probe.Law O) (p q : O → Probe.Law W)
    (u : O → Probe.Law I) (word : O → I → W → A) (j : A →₀ ℕ) :
    avg m (fun o => |momentRead j (jointChannel u p word o) -
      momentRead j (jointChannel u q word o)|) ≤ (2 * testSize j) * jointL1 m n p q := by
  have step (o : O) : |momentRead j (jointChannel u p word o) -
      momentRead j (jointChannel u q word o)| ≤ testSize j * posteriorL1 (p o) (q o) := by
    simp only [momentRead,jointChannel,atoms_read]
    refine (abs_avg_sub _ _ _).trans ?_
    rw [← avg_const (u o) (testSize j * posteriorL1 (p o) (q o))]
    apply Probe.mono
    intro i
    refine (clippedMonomial_variation j (push (p o) (word o i)).w (push (q o) (word o i)).w).trans ?_
    exact mul_le_mul_of_nonneg_left (push_l1 (p o) (q o) (word o i)) (by unfold testSize; positivity)
  refine (Probe.mono m step).trans ?_
  rw [Probe.scale,mul_comm (2:ℝ),mul_assoc]
  exact mul_le_mul_of_nonneg_left (posterior_under_jointL1 m n p q) (by unfold testSize; positivity)

end Response.ERLower.ReportFixed

#print axioms Response.ERLower.ReportFixed.moment_under_jointL1
