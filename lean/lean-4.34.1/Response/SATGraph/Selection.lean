module

public import Response.SATGraph.Bulk
public import Response.SATGraph.RepairCost
public import Response.SATGraph.CountLaw
@[expose] public section

/-!
# Conditioning on support before drawing injections

An infeasible request string does not have a uniform distribution on
injections. Work on the actual subtype. Store the full hidden word long
enough to permit the second selection, but not in a public ticket.
-/

open scoped Classical
open Finset Equiv Response.ER Response.ER.Probe Response.ER.Pins
noncomputable section
namespace Response.SATGraph

variable {W X Y : Type} [Fintype W] [Fintype X] [Fintype Y]
  (q : Probe.Law W) (P Q : W → Prop)

theorem mass_keep (f : W → ℝ) :
    avg q (fun w => (keep P).bit w * f w) =
      ∑ w : {w // P w}, q.w w * f w := by
  simp only [avg,keep,ite_mul,one_mul,zero_mul,mul_ite,mul_zero,← sum_filter]
  exact sum_subtype (p:=P) _ (by simp) _

theorem prob_keep : prob q (keep P) = ∑ w : {w // P w}, q.w w := by
  simpa only [prob,mul_one] using mass_keep q P (fun _ => 1)

def select (h : bad q P < 1) : Probe.Law {w // P w} where
  w w := q.w w * (prob q (keep P))⁻¹
  nonneg w := mul_nonneg (q.nonneg _) (inv_nonneg.mpr (Pins.mem _ _).1)
  total := by
    have hp : 0 < prob q (keep P) := by unfold bad at h; linarith
    rw [← sum_mul,← prob_keep,mul_inv_cancel₀ hp.ne']

variable {q P} (h : bad q P < 1)

theorem avg_select (f : W → ℝ) :
    avg (select q P h) (fun w => f w) = avg (after q (keep P)) f := by
  have hp : 0 < prob q (keep P) := by unfold bad at h; linarith
  apply mul_left_cancel₀ hp.ne'
  rw [bayes,mass_keep]
  simp only [avg,select,mul_sum]
  apply sum_congr rfl
  intro w _
  field_simp

theorem select_image : push (select q P h) Subtype.val = after q (keep P) := by
  apply law_ext
  intro f
  rw [avg_push]
  exact avg_select h _

theorem second_bad (sub : ∀ w, Q w → P w) :
    bad (select q P h) (fun w => Q w.val) ≤ bad q Q := by
  rw [← bad_image (select q P h) Subtype.val Q,select_image]
  exact bad_nested q sub

theorem select_twice (sub : ∀ w, Q w → P w) (hq : bad q Q < 1) :
    push (after (select q P h) (keep (fun w => Q w.val))) Subtype.val =
      after q (keep Q) := by
  let v := select q P h
  let H := keep (fun w : {w // P w} => Q w.val)
  have hp : 0 < prob q (keep P) := by unfold bad at h; linarith
  have hc : 0 < prob v H := by
    have hh : bad v (fun w => Q w.val) < 1 :=
      lt_of_le_of_lt (second_bad Q h sub) hq
    unfold bad at hh
    exact sub_pos.mp (by unfold H; linarith : 0 < prob v H - 0)
  have scale (f : W → ℝ) : prob q (keep P)*avg v (fun w => H.bit w * f w.val) =
      avg q (fun w => (keep Q).bit w * f w) := by
    change prob q (keep P) * avg (select q P h) (fun w => (keep Q).bit w.val*f w.val) = _
    rw [avg_select h (fun w => (keep Q).bit w*f w),bayes]
    apply congrArg (avg q)
    funext w
    by_cases e : Q w
    · simp [keep,e,sub w e]
    · simp [keep,e]
  have mass : prob q (keep P)*prob v H = prob q (keep Q) := by
    simpa only [prob,mul_one] using scale (fun _ => 1)
  apply law_ext
  intro f
  apply mul_left_cancel₀ (mul_pos hp hc).ne'
  rw [avg_push,mul_assoc,bayes,mass,bayes]
  exact scale f

theorem joint_after (q : Probe.Law W) (K : W → Probe.Law Y) (G : W → Prop) :
    after (joint q K) (keep (fun z => G z.1)) = joint (after q (keep G)) K := by
  have h : prob (joint q K) (keep (fun z => G z.1)) = prob q (keep G) := by
    unfold prob
    rw [avg_joint]
    apply congrArg (avg _)
    funext x
    exact avg_const (K x) ((keep G).bit x)
  apply law_weights
  intro z
  unfold after
  simp only [h]
  split
  · simp only [joint,keep]; ring
  · rfl

theorem joint_bad (q : Probe.Law W) (K : W → Probe.Law Y) (G : W → Prop) :
    bad (joint q K) (fun z => G z.1) = bad q G := by
  unfold bad prob
  rw [avg_joint]
  congr 1
  apply congrArg (avg _)
  funext x
  exact avg_const (K x) ((keep G).bit x)

end Response.SATGraph
