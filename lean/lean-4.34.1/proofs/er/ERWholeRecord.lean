module

public import ERRequestSplit
@[expose] public section

/-! The same latent receipt records both experiments. Drawing the
transcript from the underlying word leaves the physical suffix intact. -/
noncomputable section
namespace Response.ERLower.SingleStage
open Equiv Finset Response.ER Response.ER.Profile Response.ER.Probe Response.SATGraph Pairing
open scoped Classical

variable {A Z Y S O L : Type} [Fintype A] [Fintype Z] [Fintype S] [Fintype O] [Fintype L]
    {rev : A → A} {m h H u H' : ℕ} (B : SingleStage rev Z Y S m h H)
    (C : SingleStage rev Z Y S u h H') (K : Z → Probe.Law O)
    (e₀ : Fin u ⊕ L ≃ Fin m)

abbrev RawReceipt (Z S L : Type) := Z × (Graph S × (L → S × S))

def release (w : RawReceipt Z S L) := push (K w.1) (fun o => ((o,w.2.1),w.2.2))

variable (fallback : Probe.Law (RawReceipt Z S L))

def deliver (x : Z × (Fin m → A)) :=
  SATGraph.mix (C.receipt id (divided e₀ x) fallback) (release K)

theorem receipt_avg (words : B.words = C.words) (x : B.Prefix)
    (F : (O × Graph S) × (L → S × S) → ℝ) :
    avg (C.deliver K e₀ fallback x.val) F =
      avg (uniform (B.Injection x)) (fun d => avg (K x.val.1) (fun o =>
        F (physicalTicket B.loggedBase B.loggedEnds (lastEdges e₀) (⟨x,d⟩,o)))) := by
  let lens := reindexLens (rev:=rev) x.val.2 e₀
  let P := Pairing.blank rev (B.words x.val.1)
  have full : Nonempty (P.Order (x.val.2 ∘ e₀)) :=
    Nonempty.map (lens.commute P) (B.matched_prefix x)
  unfold deliver receipt divided
  dsimp only [id_eq]
  rw [← words]
  rw [dite_eq_left full,avg_mix,avg_push]
  simp only [release,avg_push]
  unfold avg
  erw [← Equiv.sum_comp (lens.commute P)]
  have count : Fintype.card (BlankOrder rev (B.words x.val.1) (x.val.2 ∘ e₀)) =
      Fintype.card (B.Injection x) := (Fintype.card_congr (lens.commute P)).symm
  simp only [Probe.uniform,count]
  refine sum_congr rfl fun d _ => ?_
  have eq := lens.sew_stays P d B.hr
  change _ * (∑ o, (K x.val.1).w o * F ((o,(P.sew (lens.apply P d) B.hr).adj),_)) = _
  rw [eq]
  rfl

end Response.ERLower.SingleStage
