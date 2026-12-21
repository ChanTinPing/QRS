module

public import ERWholeRecord
@[expose] public section

/-! Compare both conditioning events on the very same receipt kernel. -/
noncomputable section
namespace Response.ERLower.SingleStage
open Equiv Finset Response.ER Response.ER.Profile Response.ER.Probe Response.SATGraph Pairing
open scoped Classical

variable {A Z Y S O L : Type} [Fintype A] [Fintype Z] [Fintype S] [Fintype O] [Fintype L]
    {rev : A → A} {m h H u H' : ℕ} (B : SingleStage rev Z Y S m h H)
    (C : SingleStage rev Z Y S u h H') (K : Z → Probe.Law O)
    (e₀ : Fin u ⊕ L ≃ Fin m)

open Response.ER.Pins
variable (fallback : Probe.Law (RawReceipt Z S L))

theorem logged_whole (words : B.words = C.words) :
    push (B.logged K) (physicalTicket B.loggedBase B.loggedEnds (lastEdges e₀)) =
      SATGraph.mix (after (prefixLaw B.q B.requests m) (keep B.event))
        (C.deliver K e₀ fallback) := by
  apply law_ext
  intro F
  rw [avg_push,logged,avg_joint,original,avg_stacked,avg_mix,← select_image B.positive,avg_push]
  apply congrArg (avg _)
  funext x
  exact (B.receipt_avg C K e₀ fallback words x F).symm

theorem logged_short (same : B.q = C.q) (letters : B.requests = C.requests) :
    SATGraph.mix (after (prefixLaw B.q B.requests m)
      (keep (fun x => Bipartite.prefixOf C.event (divided e₀ x)))) (C.deliver K e₀ fallback) =
      SATGraph.mix (C.repairPrefix id fallback) (release K) := by
  have he := select_push (q:=prefixLaw B.q B.requests m) (divided e₀)
    (Bipartite.prefixOf (I:=L) C.event)
  rw [split_prefix B C e₀ same letters] at he
  apply law_ext
  intro F
  rw [avg_mix,repairPrefix,avg_mix,avg_mix,← he,avg_push]
  simp only [deliver,avg_mix]

theorem whole_to_repair (same : B.q = C.q) (letters : B.requests = C.requests)
    (words : B.words = C.words)
    {D : Type} [Fintype D] [DecidableEq D]
    (code : (O × Graph S) × (L → S × S) → D → Bool) (inj : Function.Injective code)
    {c : ℝ} (hc : 0 ≤ c) :
    entropy (push (B.logged K) (physicalTicket B.loggedBase B.loggedEnds (lastEdges e₀))) ≤
      entropy (SATGraph.mix (C.repairPrefix id fallback) (release K)) +
      (bad (prefixLaw B.q B.requests m) B.event + bad (prefixLaw C.q C.requests u) C.event) *
        (Fintype.card D*c) + Fintype.card D*Real.exp (-c) := by
  rw [logged_whole B C K e₀ fallback words, ← logged_short B C K e₀ fallback same letters,
    ← prefix_charge B C e₀ same letters]
  exact two_guards _ _ _ _ code inj hc

#print axioms whole_to_repair
end Response.ERLower.SingleStage
