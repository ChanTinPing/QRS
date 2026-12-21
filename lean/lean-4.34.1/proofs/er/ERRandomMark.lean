module

public import Response.ERLower.SingleMarkSym
@[expose] public section

/-! The visible record may contain a randomized transcript sampled
from the actual hidden input. Permuting or flipping the ordered edges
does not change that input. -/
noncomputable section
namespace Response.ERLower.SingleStage
open Equiv Finset Response.ER Response.ER.Profile Response.ER.Probe Response.SATGraph Pairing
open scoped Classical

variable {A Z Y S O : Type} [Fintype A] [Fintype Z] [Fintype S] [Fintype O]
    {rev : A → A} {m h H : ℕ} (B : SingleStage rev Z Y S m h H) (K : Z → Probe.Law O)

def logged := joint B.original (fun w => K (B.raw w))

def loggedBase (w : B.Hidden × O) := (w.2,(B.state w.1).adj)

def loggedEnds (w : B.Hidden × O) := B.endpoints w.1

theorem exchange_log (C : B.Symmetry)
    (F : O × Graph S → ((Fin m × Bool) ↪ S) → ℝ) :
    avg (B.logged K) (fun w => F (B.loggedBase w)
      (C.slots.toEmbedding.trans (B.loggedEnds w))) =
    avg (B.logged K) (fun w => F (B.loggedBase w) (B.loggedEnds w)) := by
  rw [logged,avg_joint,avg_joint]
  exact C.exchange_records B (B.markBase id) (B.anchor_base C id)
    (fun p e => avg (K p.1) (fun o => F (o,p.2) e))

theorem logged_entropy [DecidableEq S] {b : ℕ} (e : Fin b ↪ Fin m)
    (sym : ∀ a, B.requests.w (rev a) = B.requests.w a)
    (good : Z → (A → ℕ) → Prop)
    (guard : ∀ z, B.event z ↔ good z.1 (demand rev (asks rev z.2))) :
    entropy (push (B.logged K) (physicalTicket B.loggedBase B.loggedEnds e)) =
      entropy (push (B.logged K) B.loggedBase) + singleMarks m b := by
  have hg (g : Perm (Fin m)) (z : Z × (Fin m → A)) :
      B.event z ↔ B.event (z.1,z.2 ∘ g) := by
    rw [guard,guard]
    have eq := funext ((reindexLens (rev:=rev) z.2 g).same_demand)
    exact ⟨fun a => eq ▸ a,fun a => eq.symm ▸ a⟩
  have hf (f : Fin m → Bool) (z : Z × (Fin m → A)) :
      B.event z ↔ B.event (z.1,flipLabel (rev:=rev) z.2 f) := by
    rw [guard,guard]
    have eq := funext ((flipLens z.2 f B.hr).same_demand)
    exact ⟨fun a => eq ▸ a,fun a => eq.symm ▸ a⟩
  refine Eq.trans ?_ (show entropy (push (B.logged K) B.loggedBase) +
      Real.log (Fintype.card (Fin b ↪ Fin m)) + (Fintype.card (Fin b):ℝ)*Real.log 2 = _ from ?_)
  · apply actual_mark_entropy
    · intro v w eq
      rw [loggedEnds,loggedEnds,B.endpoints_graph,B.endpoints_graph]
      exact congrArg Prod.snd eq
    · intro g F
      exact B.exchange_log K (B.reorderSymmetry g (hg g)) F
    · intro a f
      let g := widenFlip e a
      let C := B.flipSymmetry g sym (hf g)
      have same := B.exchange_log K C (fun y d =>
        f (y,fun i => (d (e i,false),d (e i,true))))
      refine Eq.trans ?_ same
      apply congrArg (avg _)
      funext w
      apply congrArg f
      refine Prod.ext rfl ?_
      funext i
      let d := B.loggedEnds w
      change displayMark (d (e i,false),d (e i,true)) (a i) =
        (d (e i,if g (e i) then true else false),d (e i,if g (e i) then false else true))
      rw [show g (e i) = a i from widen_here e a i]
      cases a i <;> rfl
  · simp only [Fintype.card_embedding_eq,Fintype.card_fin,singleMarks,logMarks]
    ring

#print axioms logged_entropy
end Response.ERLower.SingleStage
