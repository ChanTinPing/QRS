module

public import ERStitchLaw
@[expose] public section

/-! No assumption of symmetry after the prefix restriction is used. -/
noncomputable section
namespace Response.ERLower.SingleStage
open Equiv Finset Response.ER Response.ER.Profile Response.ER.Probe Response.SATGraph Pairing
open scoped Classical

variable {A Z Y S L U : Type} [Fintype A] [Fintype Z] [Fintype S] [Fintype Y]
    [Fintype L] [Fintype U] [Nonempty S] [Nonempty A] {rev : A → A} {m h H : ℕ}
    (B : SingleStage rev Z Y S m h H) (u : Probe.Law U) (star : U → Fin h → A)
    (layout : L × Bool ≃ Fin h)

variable {O : Type} [Fintype O] {m₀ H₀ : ℕ}
    (W : SingleStage rev Z Y S m₀ h H₀) (e : Fin m ⊕ L ≃ Fin m₀)

private def dummy : Probe.Law (RawReceipt Z S L) :=
  push B.q (fun z => (z,(fun _ _ => False),fun _ =>
    (Classical.choice (inferInstance : Nonempty S),Classical.choice (inferInstance : Nonempty S))))

theorem marked_to_row (same : W.q = B.q) (letters : W.requests = B.requests)
    (words : W.words = B.words) (t : ℕ)
    (view : Y → Window.Transcript (S × A) t → O)
    {D : Type} [Fintype D] [DecidableEq D]
    (code : (O × Graph S) × (L → S × S) → D → Bool) (inj : Function.Injective code)
    {c : ℝ} (hc : 0 ≤ c) :
    entropy (push (W.logged (B.wiredLabel t view))
      (physicalTicket W.loggedBase W.loggedEnds (lastEdges e))) ≤
      entropy (B.rowRepair u star layout t) +
      (bad (prefixLaw W.q W.requests m₀) W.event + bad (prefixLaw B.q B.requests m) B.event) *
        (Fintype.card D*c) + Fintype.card D*Real.exp (-c) := by
  refine (W.whole_to_repair B (B.wiredLabel t view) e (B.dummy (L:=L))
    same letters words code inj hc).trans ?_
  exact add_le_add (add_le_add (B.prefix_output_le u star layout _ t view) le_rfl) le_rfl

def repairEntropy (t : ℕ) := entropy (B.rowRepair u star layout t)

theorem marked_to_row_dec [dec : DecidableEq S] [dl : DecidableEq L] (same : W.q = B.q) (letters : W.requests = B.requests)
    (words : W.words = B.words) (t : ℕ)
    (view : Y → Window.Transcript (S × A) t → O)
    {D : Type} [Fintype D] [DecidableEq D]
    (code : (O × Graph S) × (L → S × S) → D → Bool) (inj : Function.Injective code)
    {c : ℝ} (hc : 0 ≤ c) :
    entropy (push (W.logged (B.wiredLabel t view))
      (physicalTicket W.loggedBase W.loggedEnds (lastEdges e))) ≤
      B.repairEntropy u star layout t +
      (bad (prefixLaw W.q W.requests m₀) W.event + bad (prefixLaw B.q B.requests m) B.event) *
        (Fintype.card D*c) + Fintype.card D*Real.exp (-c) := by
  have eq : dec = Classical.typeDecidableEq S := Subsingleton.elim _ _
  subst dec
  have eqL : dl = Classical.typeDecidableEq L := Subsingleton.elim _ _
  subst dl
  exact marked_to_row B u star layout W e same letters words t view code inj hc

#print axioms marked_to_row
end Response.ERLower.SingleStage
