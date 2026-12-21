module

public import ERReportOutward
public import Response.ERLower.SingleStage
@[expose] public section

/-! Remove the original stock guard from a bounded prefix test with an
explicit cost. Outside the safe set the physical continuation is given
a bounded fallback; no request or star independence is used after
conditioning on the bands. -/
open scoped Classical BigOperators
open Finset Response.ER Response.ER.Probe Response.ER.Pins Response.SATGraph
noncomputable section
namespace Response.ERLower.ReportFixed

variable {X : Type} [Fintype X]

theorem selectedPrefix_test_bias (q : Probe.Law X) (P : X → Prop) (f : X → ℝ)
    {δ B : ℝ} (hd : bad q P ≤ δ) (hd' : δ < 1) (hf : ∀ x, |f x| ≤ B) :
    |avg (select q P (hd.trans_lt hd')) (fun x => f x.val) - avg q f| ≤
      2 * B * δ / (1-δ) := by
  have hb : 0 ≤ B := (Probe.nonneg q (fun x => abs_nonneg (f x))).trans
    ((Probe.mono q hf).trans_eq (avg_const q B))
  have hn : 0 ≤ bad q P := sub_nonneg.mpr (Pins.mem _ _).2
  have h : 0 < prob q (keep P) := by unfold bad at hd; linarith only [hd,hd']
  have e : avg (select q P (hd.trans_lt hd')) (fun x => f x.val) =
      avg q (fun x => (keep P).bit x * f x) / prob q (keep P) := by
    rw [avg_select]
    apply (eq_div_iff h.ne').mpr
    rw [mul_comm]
    exact bayes q (keep P) f
  have ha : avg q (fun x => |(keep P).bit x - 1|) = bad q P := by
    rw [bad_avg]
    apply congrArg (avg q)
    funext x
    by_cases hx : P x <;> simp [keep,hx]
  rw [e]
  have hU := normalizedTilt_bound q (keep P).bit f 1 B h hf
  rw [ha] at hU
  refine hU.trans ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hd (by positivity)) h.le).trans ?_)
  exact div_le_div_of_nonneg_left (mul_nonneg (by positivity) (hn.trans hd))
    (sub_pos.mpr hd') (by unfold bad at hd; linarith only [hd])

variable {A Z Y S : Type} [Fintype A] [Fintype Z] [Fintype S] {rev : A → A}
  {m h H : ℕ} (B : SingleStage rev Z Y S m h H)

def continuedPrefixTest (f : B.Hidden → ℝ) (fallback : Z × (Fin m → A) → ℝ)
    (z : Z × (Fin m → A)) : ℝ :=
  if hz : B.event z then
    letI := B.matched_prefix ⟨z,hz⟩
    avg (uniform (B.Injection ⟨z,hz⟩)) (fun w => f ⟨⟨z,hz⟩,w⟩)
  else fallback z

theorem continuedPrefixTest_bound (f : B.Hidden → ℝ) (fallback : Z × (Fin m → A) → ℝ)
    (D : ℝ) (hf : ∀ w, |f w| ≤ D) (hg : ∀ z, |fallback z| ≤ D) (z : Z × (Fin m → A)) :
    |continuedPrefixTest B f fallback z| ≤ D := by
  unfold continuedPrefixTest
  split
  · exact (abs_avg _ _).trans ((Probe.mono _ (fun x => hf _)).trans_eq (avg_const _ D))
  · exact hg z

/-- This applies the safe-set payment to the actual original trial whose
hidden row includes a uniform compatible injection. -/
theorem original_prefix_guard_error (f : B.Hidden → ℝ) (fallback : Z × (Fin m → A) → ℝ)
    {δ D : ℝ} (hd : bad (prefixLaw B.q B.requests m) B.event ≤ δ) (hd' : δ < 1)
    (hf : ∀ w, |f w| ≤ D) (hg : ∀ z, |fallback z| ≤ D) :
    |avg B.original f -
      avg (prefixLaw B.q B.requests m) (continuedPrefixTest B f fallback)| ≤
      2 * D * δ / (1 - δ) := by
  have eq : avg B.original f = avg (select (prefixLaw B.q B.requests m) B.event (hd.trans_lt hd'))
      (fun z => continuedPrefixTest B f fallback z.val) := by
    rw [SingleStage.original, avg_stacked]
    apply congrArg (avg _)
    funext z
    unfold continuedPrefixTest
    rw [dite_eq_left z.property]
  rw [eq]
  exact selectedPrefix_test_bias _ _ _ hd hd' (continuedPrefixTest_bound B f fallback D hf hg)

end Response.ERLower.ReportFixed

#print axioms Response.ERLower.ReportFixed.original_prefix_guard_error
