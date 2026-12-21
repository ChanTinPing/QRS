module

public import Response.ERLower.PosteriorStability
@[expose] public section

/-! A chronological hybrid of a finite run pays each row once under the
original visited state. States may encode the entire visible history. -/
open Finset Real Response.ER Response.ER.Probe
open scoped Classical BigOperators
noncomputable section
namespace Response.ERLower
variable {X : Type} [Fintype X]

abbrev Kernel (X : Type) [Fintype X] := X → Probe.Law X

def kernelRun : List (Kernel X) → (X → ℝ) → X → ℝ
  | [], f => f
  | p::ps, f => fun x => avg (p x) (kernelRun ps f)

def hybridBudget : List (Kernel X) → List (Kernel X) → X → ℝ
  | p::ps, q::qs => fun x => posteriorL1 (p x) (q x) + avg (p x) (hybridBudget ps qs)
  | _, _ => fun _ => 0

theorem probe_avg_abs (μ : Probe.Law X) (f : X → ℝ) :
    |avg μ f|≤avg μ (fun x => |f x|) := by
  unfold avg
  refine (abs_sum_le_sum_abs _ _).trans_eq ?_
  simp_rw [abs_mul,abs_of_nonneg (μ.nonneg _)]

theorem avg_row_diff (p q : Probe.Law X) (f : X → ℝ) (hf : ∀ x,|f x|≤1) :
    |avg p f-avg q f|≤posteriorL1 p q := by
  unfold avg posteriorL1
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  apply sum_le_sum
  intro x _
  rw [← sub_mul,abs_mul]
  have h := mul_le_mul_of_nonneg_left (hf x) (abs_nonneg (p.w x-q.w x))
  simpa only [mul_one] using h

theorem run_abs (ps : List (Kernel X)) (f : X → ℝ) (hf : ∀ x,|f x|≤1) :
    ∀ x,|kernelRun ps f x|≤1 := by
  induction ps with
  | nil => exact hf
  | cons p ps ih =>
    intro x
    unfold kernelRun
    exact (probe_avg_abs (p x) _).trans ((Probe.mono _ ih).trans_eq (avg_const _ _))

theorem chronological_hybrid (p q : List (Kernel X)) (h : p.length=q.length)
    (f : X → ℝ) (hf : ∀ x,|f x|≤1) :
    ∀ x,|kernelRun p f x-kernelRun q f x|≤hybridBudget p q x := by
  induction p generalizing q with
  | nil =>
    cases q with
    | nil => intro x; simp [kernelRun,hybridBudget]
    | cons a l => simp at h
  | cons a l ih =>
    cases q with
    | nil => simp at h
    | cons b m =>
      simp only [List.length_cons,Nat.succ.injEq] at h
      intro x
      simp only [kernelRun,hybridBudget]
      refine (abs_sub_le _ (avg (a x) (kernelRun m f)) _).trans ?_
      have He : |avg (a x) (kernelRun l f)-avg (a x) (kernelRun m f)|
          ≤ avg (a x) (hybridBudget l m) := by
        rw [← avg_sub]
        refine (probe_avg_abs _ _).trans (Probe.mono _ ?_)
        exact ih m h
      have Hg := avg_row_diff (a x) (b x) (kernelRun m f) (run_abs m f hf)
      linarith only [He,Hg]

theorem avg_chronological_hybrid (μ : Probe.Law X)
    (p q : List (Kernel X)) (h : p.length=q.length)
    (f : X → ℝ) (hf : ∀ x,|f x|≤1) :
    |avg μ (kernelRun p f)-avg μ (kernelRun q f)|≤avg μ (hybridBudget p q) := by
  rw [← avg_sub]
  exact (probe_avg_abs μ _).trans (Probe.mono _ (chronological_hybrid p q h f hf))

end Response.ERLower

#print axioms Response.ERLower.avg_chronological_hybrid
