module

public import ERReportStageRateStock
@[expose] public section

/-! The original left sample chooses a hole, not a hole whose siblings
happen to leave. This connector removes precisely that extra visible
condition on the genuine original experiment. -/
open scoped Classical BigOperators
open Finset Real Response.ER Response.ER.Probe Response.ER.Pins
open Response.SATGraph Response.SATGraph.Pairing
noncomputable section
namespace Response.ERLower.ReportFixed

private theorem both_keeps {X : Type} [Fintype X] (q : Probe.Law X) (H E : X → Prop)
    (pos : 0 < prob q (keep (fun x => H x ∧ E x))) :
    after (after q (keep H)) (keep E) = after q (keep (fun x => H x ∧ E x)) := by
  have eq := rootRate_two_visible q H E
  have p : 0 < prob q (keep H) := by
    rw [eq] at pos
    exact pos_of_mul_pos_left pos (Pins.mem _ _).1
  have u : 0 < prob (after q (keep H)) (keep E) := by
    rw [eq] at pos
    exact pos_of_mul_pos_right pos p.le
  apply law_weights
  intro x
  conv_lhs => rw [after,dite_eq_left u]
  conv_rhs => rw [after,dite_eq_left pos]
  change ((after q (keep H)).w x * (keep E).bit x) *
    (prob (after q (keep H)) (keep E))⁻¹ =
    (q.w x * (keep (fun x => H x ∧ E x)).bit x) *
      (prob q (keep (fun x => H x ∧ E x)))⁻¹
  rw [show (after q (keep H)).w x =
      (q.w x * (keep H).bit x) * (prob q (keep H))⁻¹ by rw [after,dite_eq_left p],eq]
  by_cases hx : H x <;> by_cases he : E x <;> simp [keep,hx,he]
  field_simp

theorem local_extra_visible_loss {X O : Type} [Fintype X] [Fintype O]
    (q : Probe.Law X) (H E : X → Prop) (emit : X → Probe.Law O)
    {c δ ε : ℝ} (hc : 0 < c) (hδ : δ < 1) (hε : ε < 1)
    (hnamed : |prob q (keep H)-c| ≤ c*δ)
    (hrooted : |prob q (keep (fun x => H x ∧ E x))-c| ≤ c*ε) :
    posteriorL1 (SATGraph.mix (after q (keep (fun x => H x ∧ E x))) emit)
      (SATGraph.mix (after q (keep H)) emit) ≤ 2 * ((δ+ε)/(1-δ)) := by
  let s := prob q (keep H)
  let v := prob (after q (keep H)) (keep E)
  have hlo : c*(1-δ) ≤ s := by have h := (abs_le.mp hnamed).1; dsimp [s]; nlinarith only [h]
  have hp : 0 < prob q (keep (fun x => H x ∧ E x)) := by
    have lo := (abs_le.mp hrooted).1
    have h : 0 < c*(1-ε) := mul_pos hc (sub_pos.mpr hε)
    nlinarith only [lo,h]
  have hi : s*(1-v) ≤ c*(δ+ε) := by
    have eq := rootRate_two_visible q H E
    have a := (abs_le.mp hnamed).2
    have b := (abs_le.mp hrooted).1
    change prob q (keep (fun x => H x ∧ E x)) = s*v at eq
    change s-c ≤ _ at a
    rw [eq] at b
    nlinarith only [a,b]
  rw [← both_keeps q H E hp]
  refine (emission_drop_guard _ _ _).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  change 1-v ≤ (δ+ε)/(1-δ)
  apply (le_div_iff₀ (sub_pos.mpr hδ)).mpr
  have hn : 0 ≤ 1-v := sub_nonneg.mpr (Pins.mem _ _).2
  have le := (mul_le_mul_of_nonneg_right hlo hn).trans hi
  nlinarith only [le, hc]

variable {Z Y A S : Type} [Fintype Z] [Fintype A] [Fintype S]
    {rev : A → A} {m h H : ℕ}
    (B : SingleStage rev Z Y S m h H) (r : S)

def stageNamedHole (x : B.Hidden) : Prop := (B.state x).Hole r

def namedInventoryRate (z : B.Prefix) : ℝ :=
  let a := B.words z.val.1 r
  ((sewBlank B.hr (B.canonicalPrefix z)).stock a:ℝ) / (slotCount (B.words z.val.1) a:ℝ)

theorem actual_named_inventory_rate :
    prob B.original (keep (stageNamedHole B r)) =
      avg (select _ _ B.positive) (namedInventoryRate B r) := by
  change avg B.original (fun x => if (B.state x).Hole r then (1:ℝ) else 0) = _
  let f : (z : B.Prefix) → Pairing rev (B.words z.val.1) → ℝ :=
    fun _ P => if P.Hole r then (1:ℝ) else 0
  have equal (x : B.Hidden) : (if (B.state x).Hole r then (1:ℝ) else 0) =
      f x.1 (B.state x) := by
    by_cases hq : (B.state x).Hole r <;> simp [f,hq] <;> assumption
  rw [congrArg (avg B.original) (funext equal),B.original_write f]
  apply congrArg (avg (select _ _ B.positive))
  funext z
  exact one_hole_probability B.hr r

theorem stage_named_rate_of_stock (p : A → ℝ) {p₀ ηN ηH : ℝ} (hH : 0 < H)
    (hp : ∀ a, p₀ ≤ p a) (hη : ηN < p₀)
    (stockBand : ∀ z : B.Prefix, ∀ a,
      |((sewBlank B.hr (B.canonicalPrefix z)).stock a:ℝ)/(H:ℝ)-p a| ≤ ηH)
    (slotBand : ∀ z : B.Prefix, ∀ a,
      |(slotCount (B.words z.val.1) a:ℝ)/(Fintype.card S:ℝ)-p a| ≤ ηN) :
    let c := (H:ℝ)/(Fintype.card S:ℝ)
    |prob B.original (keep (stageNamedHole B r))-c| ≤ c*((ηH+ηN)/(p₀-ηN)) := by
  let c := (H:ℝ)/(Fintype.card S:ℝ)
  rw [actual_named_inventory_rate]
  have hb := abs_avg_sub (select _ _ B.positive) (namedInventoryRate B r) (fun _ => c)
  rw [avg_const] at hb
  refine hb.trans ((Probe.mono _ (g := fun _ => c*((ηH+ηN)/(p₀-ηN))) ?_).trans_eq (avg_const _ _))
  intro z
  let _ : Nonempty S := ⟨r⟩
  exact (hole_stock_relative (M := Fintype.card S) (H := H)
    (p := p (B.words z.val.1 r)) (by positivity) (by positivity) hη (hp _)
    (slotBand z _) (stockBand z _)).2

end Response.ERLower.ReportFixed

#print axioms Response.ERLower.ReportFixed.local_extra_visible_loss
#print axioms Response.ERLower.ReportFixed.stage_named_rate_of_stock
