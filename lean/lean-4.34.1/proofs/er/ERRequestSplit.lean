module

public import ERRandomMark
public import Response.ERLower.SingleRepairBridge
public import Response.SATGraph.CountLaw
@[expose] public section

/-! Reindex the entire list before applying either guard. -/
noncomputable section
namespace Response.ERLower.SingleStage
open Equiv Finset Response.ER Response.ER.Profile Response.ER.Probe Response.SATGraph Pairing
open scoped Classical

variable {A Z Y S O L : Type} [Fintype A] [Fintype Z] [Fintype S] [Fintype O] [Fintype L]
    {rev : A → A} {m h H u H' : ℕ} (B : SingleStage rev Z Y S m h H)
    (C : SingleStage rev Z Y S u h H') (K : Z → Probe.Law O)
    (e₀ : Fin u ⊕ L ≃ Fin m)

def divided (e₀ : Fin u ⊕ L ≃ Fin m) (x : Z × (Fin m → A)) : Z × (Fin u ⊕ L → A) :=
  (x.1,x.2 ∘ e₀)

def lastEdges (e₀ : Fin u ⊕ L ≃ Fin m) : L ↪ Fin m :=
  ⟨fun j => e₀ (.inr j),e₀.injective.comp Sum.inr_injective⟩

theorem split_prefix (same : B.q = C.q) (letters : B.requests = C.requests) :
    push (prefixLaw B.q B.requests m) (divided e₀) = C.repairLatent (L:=L) := by
  apply law_ext
  intro f
  rw [avg_push,B.prefix_cross,same,letters,repairLatent,Bipartite.sample,avg_joint,avg_joint]
  apply congrArg (avg C.q)
  funext z
  exact (iid_reindex e₀.symm C.requests (fun a => f (z,a))).symm

theorem prefix_charge (same : B.q = C.q) (letters : B.requests = C.requests) :
    bad (prefixLaw B.q B.requests m) (fun x => Bipartite.prefixOf C.event (divided e₀ x)) =
      bad (prefixLaw C.q C.requests u) C.event := by
  rw [← bad_image,split_prefix B C e₀ same letters,repairLatent,Bipartite.prefix_bad,
    C.prefix_cross]
  rfl

end Response.ERLower.SingleStage
