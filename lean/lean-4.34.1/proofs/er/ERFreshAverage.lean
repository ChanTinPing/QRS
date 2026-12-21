module

public import ERFreshFit
@[expose] public section

/-! Disintegrate the actual addition at a fixed public degree.
The old pin answers depend only on the sampled words. -/
noncomputable section
namespace Response.ERLower.SingleStage
open Equiv Finset Response.ER Response.ER.Profile Response.ER.Probe Response.SATGraph Pairing
open scoped Classical

variable {A Z Y S : Type} [Fintype A] [Fintype Z] [Fintype S]
    {rev : A → A} {m h H : ℕ} (B : SingleStage rev Z Y S m h H)

variable [Fintype Y] [Nonempty S] [Nonempty A] {U L : Type} [Fintype U] [Fintype L]
    (u : Probe.Law U) (star : U → Fin h → A) (layout : L × Bool ≃ Fin h)

def freshTest (t : ℕ) (F : AddLog Y S A h t → ℝ) (z : Z × (Fin m → A)) :=
  avg (B.readPins t z.1) (fun o => avg u (fun x =>
    orderRead B.hr (Sum.elim (B.words z.1) (star x)) (Sum.elim z.2 (star x))
      (fun g => F (B.label z.1,o,g))))

omit [Fintype Y] [Nonempty S] [Nonempty A] in
theorem attached_actual (w : B.Hidden) (v : Fin h → A) (f : Graph (S ⊕ Fin h) → ℝ) :
    avg (B.attachLaw w v) f = attachedRead B.hr (B.state w) v f := by
  have att : Nonempty (Attachment (B.state w) v) :=
    buffer_attachment _ _ (fun s => by rw [Fintype.card_fin]; exact B.stock_buffer w s)
  rw [attachLaw,avg_push,attachedRead,dite_eq_left att]

theorem fresh_average {r₀ c : ℝ} (pos : 0 ≤ r₀) (fit : B.Enough r₀) (hc : 0 ≤ c)
    (t : ℕ) (F : AddLog Y S A h t → ℝ)
    (short : ∀ y o, ShortGraph c (fun g => F (y,o,g))) :
    avg (B.rowAdd u star layout t) F ≤
      avg (select _ _ B.positive) (fun z => B.freshTest u star t F z.val) +
        h*r₀*(h*(8*c)) := by
  rw [B.add_actual,original,avg_stacked]
  let fee := h*r₀*(h*(8*c))
  have lift {X : Type} [Fintype X] (q : Probe.Law X) (f g : X → ℝ)
      (cmp : ∀ x, f x ≤ g x + fee) : avg q f ≤ avg q g + fee := by
    have hh := Probe.mono q cmp
    rwa [Probe.add,avg_const] at hh
  refine lift _ _ _ (fun z => ?_)
  unfold readAdd freshTest raw
  rw [Probe.swap (uniform (B.Injection z)) (B.readPins t z.val.1)]
  refine lift _ _ _ (fun o => ?_)
  rw [Probe.swap (uniform (B.Injection z)) u]
  refine lift _ _ _ (fun x => ?_)
  simp_rw [B.attached_actual]
  exact B.open_prefix pos fit hc z (star x) _ (short _ _)

#print axioms fresh_average
end Response.ERLower.SingleStage
