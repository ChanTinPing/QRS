module

public import Response.SATGraph.Visit
@[expose] public section

/-!
# Undoing the private conditioning inside one public observation

We first integrate the new and old words jointly, not independently
after learning their common seating.  Only then is the colour of the
new word averaged out.  The outcome retains its true public tag.
-/

open scoped Classical
open Finset Response.ER Response.ER.Probe Response.ER.Pins
noncomputable section
namespace Response.SATGraph
namespace Slate.Garden
open Bipartite
open scoped Slate.SlotEquality
set_option maxHeartbeats 450000

variable {A D X Γ : Type} [Fintype A] [Fintype X] [Fintype D]
    {n b m H t : ℕ} [NeZero b] [NeZero H] {d : ℝ}
    {M : Garden A X D b} (B : M.Safe n m H d)
    [Fintype Γ] [Nonempty Γ] [Nonempty A]
    (loc : Fin n ↪ Γ) (next : Fin (n+1) ↪ Γ) (c : Bool)
    (g : Sheet D (Addr Γ A b) (n+1) b t → (Fin (n+1) → X) → ℝ)

def placedQuery (p : Slot (n+1) b) (s : Window.Transcript (Addr Γ A b) t)
    (w : (stage B).Hidden) (x : X) :=
  ((stage B).state w).growing (M.omitAt (p.2,c) x) fun G =>
    g (p,(M.tag ∘ expand p.1 x ((stage B).raw w),Graph.place (markedSites p.1 (p.2,c))
      (Graph.pin G)),moved next p.1 ∘ s) (expand p.1 x ((stage B).raw w))

theorem single_seating (p : Slot (n+1) b) (s : Film B Γ t) (a : Color M) :
    avg (collect B loc (p.2,c) s a) (fun u =>
      avg (conditionalWord B loc c (p,s,a,u)) (g (reinsert B next c t (p,s,a,u)))) =
    avg (inCell M.q M.tag a) (fun x =>
      avg (castLaw B loc s) fun w => placedQuery B next c g p s.2 w.val x.val) := by
  let f := fun (i : Fin (b+b-1) → Fin H) (x : FreshWord M a) (w : (stage B).Inside s.1) =>
    g (reinsert B next c t (p,s,a,i)) (expand p.1 x.val ((stage B).raw w.val))
  simp only [conditionalWord,avg_push]
  refine (Offer.raw _ _ (issue B (p.2,c) s.1 a) f).trans ?_
  apply congrArg (avg _)
  funext x
  apply congrArg (avg _)
  funext w
  refine Eq.trans ?_ (physical_issue B (p.2,c) s.1 a x w (fun G =>
    g (p,(M.tag ∘ expand p.1 x.val ((stage B).raw w.val),Graph.place (markedSites p.1 (p.2,c))
      (Graph.pin G)),moved next p.1 ∘ s.2) (expand p.1 x.val ((stage B).raw w.val))))
  apply congrArg (avg _)
  funext i
  have hw : M.tag ∘ (stage B).raw w.val = s.1.val.1 :=
    congrArg Prod.fst w.property
  rw [tag_expand,hw,show M.tag x.val = a.val from x.property]
  rfl

theorem single_visit (p : Slot (n+1) b) (s : Film B Γ t) :
    avg (active (push M.q M.tag)) (fun a =>
      avg (collect B loc (p.2,c) s a) (fun u =>
      avg (conditionalWord B loc c (p,s,a,u)) (g (reinsert B next c t (p,s,a,u))))) =
    avg (castLaw B loc s) (fun w => avg M.q (placedQuery B next c g p s.2 w.val)) := by
  simp only [single_seating]
  refine (cell_avg M.q M.tag (fun x => avg (castLaw B loc s)
    fun w => placedQuery B next c g p s.2 w.val x)).trans ?_
  rw [Probe.swap]


end Slate.Garden
end Response.SATGraph
