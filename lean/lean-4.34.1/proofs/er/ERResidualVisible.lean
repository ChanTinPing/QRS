module

public import ERReportJointObserved
@[expose] public section

/-! Re-index a finite joint experiment by any injective visible code.
Only positive atoms need a conditional-law identity. -/
noncomputable section
namespace Response.ERLower.Macro
open Filter Finset Response.ER Response.ER.Profile Response.ER.Probe
open Response.SATGraph hiding Slots
open ReportFixed MeasureTheory
open scoped Classical Topology BoundedContinuousFunction

open Response.ER.Pins

variable {I O W : Type} [Fintype I] [Fintype O] [Fintype W]
    (J : Probe.Law (O × W)) (m : Probe.Law I) (code : I → O)
    (q : I → Probe.Law W)

def Presents : Prop :=
  ∀ f : O × W → ℝ, avg J f = avg m (fun i => avg (q i) (fun w => f (code i,w)))

theorem observe_read (f : O → ℝ) :
    avg (observeJoint J) f = avg J (fun a => f a.1) := by
  change avg (push J Prod.fst) f = _
  rw [avg_push]

private theorem slice_weight (i : I) (hc : Function.Injective code) (rep : Presents J m code q)
    (f : W → ℝ) :
    (observeJoint J).w (code i) * avg (hiddenAfter J (code i)) f = m.w i * avg (q i) f := by
  calc
    _ = avg J (fun a => if a.1 = code i then f a.2 else 0) := by
      simp only [avg,mul_sum,← mul_assoc,ownJoint_weight,Fintype.sum_prod_type]
      rw [Finset.sum_eq_single (code i) (s := (univ : Finset O))]
      · simp
      · intro b _ hb
        simp [hb]
      · simp
    _ = _ := by
      rw [rep]
      unfold avg
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        simp [hc.ne hj]
      · simp

theorem read_presentation (hc : Function.Injective code) (rep : Presents J m code q)
    (f : O → Probe.Law W → ℝ) :
    avg (observeJoint J) (fun o => f o (hiddenAfter J o)) =
      avg m (fun i => f (code i) (q i)) := by
  rw [observe_read,rep]
  simp only [avg_const]
  apply Finset.sum_congr rfl
  intro i _
  obtain hz|hp := (m.nonneg i).eq_or_lt
  · rw [← hz,zero_mul,zero_mul]
  have w := slice_weight J m code q i hc rep (fun _ => 1)
  simp only [avg_const,mul_one] at w
  have eq : hiddenAfter J (code i) = q i := by
    apply law_ext
    intro g
    exact mul_left_cancel₀ hp.ne' (by simpa only [w] using slice_weight J m code q i hc rep g)
  dsimp only
  rw [eq]

#print axioms read_presentation
end Response.ERLower.Macro
