module

public import Response.SATGraph.PublicFibre
public import Response.SATGraph.MacroMean
@[expose] public section

/-!
# One-sided comparison by short tests

Conditioning on a high probability event and reweighing a separate
small marked set are different costs. The first pays the diameter; the
second pays only for the number of marked slots. No coupling has to be
measurably chosen across hidden backgrounds.
-/

open scoped Classical
open Real Finset Response.ER Response.ER.Probe Response.ER.Pins Response.Observation
noncomputable section
namespace Response.SATGraph

variable {W Y I : Type} [Fintype W] [Fintype Y] [Fintype I]
    {e : Y → I → Bool} {c a b : ℝ} {q p u : Probe.Law Y}

def ShortOrder (e : Y → I → Bool) (c : ℝ) (q p : Probe.Law Y) (b : ℝ) : Prop :=
  ∀ F : Y → ℝ, IsShort e c F → avg q F ≤ avg p F + b

namespace ShortOrder

theorem of_move (h : Move e c q p b) : ShortOrder e c q p b :=
  fun _ => h.compare e c

theorem trans (h : ShortOrder e c q p a) (g : ShortOrder e c p u b) :
    ShortOrder e c q u (a+b) := by
  intro F hf
  linarith [h F hf,g F hf]

theorem mono (h : ShortOrder e c q p a) (hab : a ≤ b) : ShortOrder e c q p b :=
  fun F hf => (h F hf).trans (add_le_add le_rfl hab)

theorem reflect (h : ShortOrder e c q p b) : ShortOrder e c p q b := by
  intro F hf
  have he : IsShort e c (fun y => -F y) := by
    intro x y
    rw [distance_reverse e c y x]
    linarith [hf y x]
  have ha := h _ he
  simp only [avg,mul_neg,sum_neg_distrib] at ha
  unfold avg
  linarith

theorem weaken (h : ShortOrder e c q p b) [DecidableEq I] (hc : 0 ≤ c)
    (hin : Function.Injective e) :
    Profile.entropy q ≤ Profile.entropy p + b + Fintype.card I * exp (-c) := by
  obtain ⟨F,hf,hd⟩ := compare_entropy e hin hc p q
  linarith [h F hf]

theorem random (r : Probe.Law W) (A B : W → Probe.Law Y) (f : W → ℝ)
    (h : ∀ z, 0 < r.w z → ShortOrder e c (A z) (B z) (f z)) :
    ShortOrder e c (mix r A) (mix r B) (avg r f) := by
  intro F hf
  rw [avg_mix,avg_mix,← Probe.add]
  apply sum_le_sum
  intro z _
  rcases (r.nonneg z).eq_or_lt with hz|hz
  · simp [← hz]
  exact mul_le_mul_of_nonneg_left (h z hz F hf) hz.le

theorem diameter (hc : 0 ≤ c) : ShortOrder e c q p (Fintype.card I * c) := by
  intro F hf
  have hh (x y : Y) : F y ≤ F x + Fintype.card I * c := by
    refine (hf x y).trans (add_le_add le_rfl ?_)
    refine (sum_le_sum (g := fun _ => c) ?_).trans_eq ?_
    · intro i _
      unfold Observation.charge
      split <;> simp [hc]
    · simp
  have h (y : Y) : F y ≤ avg p F + Fintype.card I * c := by
    have hh' := Probe.mono p (fun x => hh x y)
    rwa [avg_const,Probe.add,avg_const] at hh'
  exact (Probe.mono q h).trans_eq (avg_const _ _)

/-- Even a zero retention rate causes no division by zero. -/
theorem restrict (r : Probe.Law W) (H : Query W) (A : W → Probe.Law Y) (hc : 0 ≤ c) :
    ShortOrder e c (mix (after r H) A) (mix r A)
      ((1 - prob r H)*(Fintype.card I*c)) := by
  intro F hf
  let g := fun w => avg (A w) F
  let d := (Fintype.card I:ℝ)*c
  let m := avg (after r H) g
  have hh (w : W) : m ≤ g w + d := by
    have h := diameter (e := e) (q := mix (after r H) A) (p := A w) hc F hf
    rwa [avg_mix] at h
  have hz := Probe.mono r (fun w => show m - g w ≤ H.bit w*m - H.bit w*g w +
      (1-H.bit w)*d from by nlinarith [mul_nonneg (sub_nonneg.mpr (H.le w)) (sub_nonneg.mpr (hh w))])
  rw [avg_mix,avg_mix]
  rw [SATGraph.avg_sub,avg_const,Probe.add,SATGraph.avg_sub,Probe.scale_right,← bayes,Probe.scale_right,SATGraph.avg_sub,avg_const] at hz
  change m ≤ avg r g + (1-prob r H)*d
  unfold prob at *
  unfold m at *
  linarith

theorem lift_mix {r s : Probe.Law W} (K : W → Probe.Law Y)
    {J : Type} [Fintype J] {d : W → J → Bool} (h : ShortOrder d c r s b)
    (hk : ∀ x y, ShortOrder e c (K x) (K y) (distance d c x y)) :
    ShortOrder e c (mix r K) (mix s K) b := by
  intro F hf
  rw [avg_mix,avg_mix]
  exact h _ (fun x y => hk y x F hf)

end ShortOrder

end Response.SATGraph
