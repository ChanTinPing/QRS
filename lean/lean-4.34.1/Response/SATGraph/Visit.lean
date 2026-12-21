module

public import Response.SATGraph.Reinsert
public import Response.SATGraph.ConditionalOffer
@[expose] public section

/-!
# Deleted-base sampling law
-/

open scoped Classical
open Finset Response.ER Response.ER.Probe Response.ER.Pins
noncomputable section
namespace Response.SATGraph

namespace Slate.Garden
open Bipartite
open scoped Slate.SlotEquality
set_option maxHeartbeats 400000

variable {A D X Γ : Type} [Fintype A] [Fintype X] [Fintype D]
    {n b m H t : ℕ} [NeZero b] [NeZero H] {d : ℝ}
    {M : Garden A X D b} (B : M.Safe n m H d)

abbrev Color (M : Garden A X D b) := Seen M.q M.tag

abbrev FreshWord (M : Garden A X D b) (a : Color M) := Cell M.q M.tag a

def issue (u : At b) (y : (stage B).Row) (a : Color M) (x : FreshWord M a) :=
  ((stage B).table y).kernel ((stage B).letters y) (Bipartite.flip ∘ M.omitAt u x.val)

omit [Fintype D] [NeZero H] in
theorem can_issue (u : At b) (w : (stage B).Hidden) (x : X) :
    Nonempty (Pairing.Attachment ((stage B).state w) (M.omitAt u x)) := by
  apply (Pairing.has_attachment _ _).mpr
  intro s
  have h := demand_bound Bipartite.flip (M.omitAt u x) s
  rw [Fintype.card_fin] at h
  exact h.trans ((Nat.sub_le _ _).trans ((stage B).qty w s))

theorem physical_issue (u : At b) (y : (stage B).Row) (a : Color M)
    (x : FreshWord M a) (w : (stage B).Inside y)
    (f : Graph (Ports n b ⊕ Fin (b+b-1)) → ℝ) :
    avg (issue B u y a x w) (fun j => f (Graph.grow y.val.2 (hand B u y j))) =
      ((stage B).state w.val).growing (M.omitAt u x.val) f := by
  have ha : Nonempty (Pairing.Attachment ((stage B).state w.val) (M.omitAt u x.val)) := can_issue B u w.val x.val
  rw [@Pairing.growing_eq _ _ _ _ _ _ _ _ _ _ ha]
  refine Eq.trans ?_ (@Tables.rows _ _ _ _ _ ((stage B).table y) _ _ _ ((stage B).letters y) w
    ((stage B).state w.val) ((stage B).shared y w) (M.omitAt u x.val) _ ha
    (fun z => f (Graph.grow ((stage B).state w.val).adj z)))
  rw [show ((stage B).state w.val).adj = y.val.2 from congrArg Prod.snd w.property]
  rfl

variable [Fintype Γ] [Nonempty Γ] [Nonempty A]
    (loc : Fin n ↪ Γ) (next : Fin (n+1) ↪ Γ) (c : Bool)

def collect (u : At b) (s : Film B Γ t) (a : Color M) :=
  Offer.law (inCell M.q M.tag a) (castLaw B loc s) (issue B u s.1 a)

def visitLaw (t : ℕ) : Probe.Law (Visit B Γ t) :=
  joint (uniform (Slot (n+1) b)) fun p =>
    joint (gallery B loc t) fun s =>
      joint (active (push M.q M.tag)) fun a => collect B loc (p.2,c) s a

def conditionalWord (z : Visit B Γ t) : Probe.Law (Fin (n+1) → X) :=
  push (Offer.afterOffer (inCell M.q M.tag z.2.2.1) (castLaw B loc z.2.1)
    (issue B (z.1.2,c) z.2.1.1 z.2.2.1) z.2.2.2)
    (fun x => expand z.1.1 x.1.val ((stage B).raw x.2.val))

def visit (t : ℕ) : Display (Visit B Γ t)
    (Sheet D (Addr Γ A b) (n+1) b t) (Fin (n+1) → X) where
  law := visitLaw B loc c t
  emit := reinsert B next c t
  answer := conditionalWord B loc c

end Slate.Garden

end Response.SATGraph
