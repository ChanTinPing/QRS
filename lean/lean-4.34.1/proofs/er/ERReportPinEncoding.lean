module

public import ERReportPinLoss
public import Response.SATGraph.Occupancy
@[expose] public section

/-! On fixed hidden words the real binary pin transcript is just the
iid address list with truthful tests appended. This gives a common
address coupling of the untouched parts of two physical pools. -/
open scoped Classical
open Finset Response.ER Response.ER.Probe Response.ER.Pins Response.SATGraph
noncomputable section
namespace Response.ERLower.ReportFixed

variable {A S W : Type} [Fintype A] [Fintype S] [Fintype W] [Nonempty A] [Nonempty S]

def pinEncoding (word : S → A) (c : S × A) : (S × A) × Bool :=
  (c, decide (word c.1 = c.2))

omit [Fintype W] in
theorem deterministic_colour_pins (words : W → S → A) (w : W) (t : ℕ) :
    pins (uniform (S × A)) (Tables.colour words) t w =
      push (iid (uniform (S × A)) (Fin t)) (fun x => pinEncoding (words w) ∘ x) := by
  have h (c : S × A) :
      toss (Tables.colour words c) w = atom (pinEncoding (words w) c).2 := by
    apply law_weights
    intro b
    by_cases hc : words w c.1 = c.2 <;> cases b <;>
      simp [toss, Tables.colour, pinEncoding, atom, Pins.flip, hc]
  unfold pins
  rw [push_iid]
  congr 1
  unfold ask
  simp_rw [h]
  apply law_ext
  intro f
  rw [avg_joint, avg_push]
  simp only [avg_atom]
  rfl

omit [Fintype A] [Fintype S] [Nonempty A] [Nonempty S] in
/-- Whenever the retained physical letters agree, the very same queries
produce the very same replies; this is pointwise over the iid addresses.
The slots which may violate the condition are charged by
`physical_pin_loss`, not by backconditioning on replies. -/
theorem pinEncoding_agrees_off (R : Finset S) (w w' : S → A)
    (he : ∀ s, s ∉ R → w s = w' s) {t : ℕ} (a : Fin t → S × A)
    (ha : ∀ j, (a j).1 ∉ R) :
    pinEncoding w ∘ a = pinEncoding w' ∘ a := by
  funext j
  simp [pinEncoding, he _ (ha j)]

end Response.ERLower.ReportFixed

#print axioms Response.ERLower.ReportFixed.deterministic_colour_pins
#print axioms Response.ERLower.ReportFixed.pinEncoding_agrees_off
