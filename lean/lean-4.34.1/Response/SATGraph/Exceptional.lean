module

public import Response.SATGraph.Repair
public import Response.SATGraph.Cells
@[expose] public section

/-!
# Decoding with an exceptional set, without revealing the exception

A sampler may fail to give a legal graph on an exceptional hidden state.
No conditioning or expurgation is performed. A decoder and its reverse need
only agree at every output of the conditional experiment at the good
states. The penalty uses the visible alphabet, not the space of hidden
configurations. The experiment itself need not expose the good-state bit.
-/

open scoped Classical
open Real Finset Response.ER Response.ER.Probe Response.ER.Pins
noncomputable section
namespace Response.SATGraph

variable {W X Y Z I : Type} [Fintype W] [Fintype X] [Fintype Y] [Fintype Z] [Fintype I]

theorem rare_code [DecidableEq I] (q : Probe.Law W) (K : W → Probe.Law X)
    (P : W → Prop) (read : X → Y) (back : Y → X)
    (good : ∀ w, P w → ∀ x, 0 < (K w).w x → back (read x) = x)
    (e : X → I → Bool) (he : Function.Injective e) {c : ℝ} (hc : 0 ≤ c) :
    Profile.entropy (mix q K) ≤ Profile.entropy (push (mix q K) read) +
      penalty (Fintype.card I) c (bad q P) := by
  let H (w : W) := push (K w) (back ∘ read)
  have equal (w : W) (hw : P w) : H w = K w := by
    apply law_ext
    intro G
    unfold H
    rw [avg_push]
    exact avg_congr fun x hx => congrArg G (good w hw x hx)
  let u := (Fintype.card I:ℝ) * c
  have short : ShortOrder e c (mix q K) (mix q H) (bad q P * u) := by
    rw [bad_avg,← Probe.scale_right]
    refine ShortOrder.random q K H _ ?_
    intro w _
    by_cases h : P w
    · rw [ite_eq_left h,zero_mul,equal w h]
      exact fun _ _ => le_of_eq (add_zero _).symm
    rw [ite_eq_right h,one_mul]
    exact ShortOrder.diameter hc
  have eq : mix q H = push (push (mix q K) read) back := by
    apply law_ext
    intro f
    simp only [H,avg_mix,avg_push,Function.comp_apply]
  have h := short.weaken hc he
  rw [eq] at h
  rw [penalty,← add_assoc]
  exact h.trans (add_le_add (add_le_add (entropy_push_le _ _) le_rfl) le_rfl)

def conditional (q : Probe.Law W) (tag : W → X) (K : W → Probe.Law Y) (x : X) :=
  mix (after q (keep (fun w => tag w = x))) K

theorem expose (q : Probe.Law W) (tag : W → X) (K : W → Probe.Law Y)
    (G : X × Y → ℝ) :
    avg (joint (push q tag) (conditional q tag K)) G =
      avg q (fun w => avg (K w) (fun y => G (tag w,y))) := by
  rw [avg_joint]
  unfold conditional
  simp only [avg_mix]
  change (∑ x, (push q tag).w x * _) = _
  simp only [← class_mass,bayes,← Probe.avg_sum]
  apply congrArg (avg q)
  funext w
  simp [keep]

end Response.SATGraph
