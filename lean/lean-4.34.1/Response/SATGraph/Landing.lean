module

public import Response.SATGraph.Dial
public import Response.SATGraph.HoleChange
@[expose] public section

/-!
# What the common dial reads after an attachment

The old reports are updated with the joint observation. Returning to
the old address list costs a deterministic 6b/H; one has not yet
removed the information from the intervention.
-/
open scoped Classical
open Finset Response.ER Response.ER.Probe Response.ER.Pins
noncomputable section
namespace Response.SATGraph
namespace Slate.Garden
open Bipartite
open scoped Slate.SlotEquality

variable {A D X Γ : Type} [Fintype A] [Fintype X] [Fintype D]
    {n b m H t : ℕ} [NeZero b] [NeZero H] {d : ℝ}
    {M : Garden A X D b} (B : M.Safe n m H d)
    [Fintype Γ] [Nonempty Γ] [Nonempty A] (loc : Fin n ↪ Γ)

variable [NeZero n] (next : Fin (n+1) ↪ Γ) (c : Bool)
    (p : Slot (n+1) b) (s : Film B Γ t) (a : Color M) (u : Fin (b+b-1) → Fin H)

def together :=
  Offer.afterOffer (inCell M.q M.tag a) (castLaw B loc s)
    (issue B (p.2,c) s.1 a) u

omit [NeZero n] in
theorem read_tip :
    push (conditionalWord B loc c (p,s,a,u)) (M.colorAt c p) =
      push (push (together B loc c p s a u) Prod.fst)
        (fun x => (M.tip (p.2,c) x.val).2) := by
  rw [conditionalWord,push_twice,push_twice,together]
  apply congrArg (push _)
  funext x
  rw [colorAt,head]

omit [NeZero n] in
theorem read_old (r : Bool) (j : Fin H) :
    push (conditionalWord B loc c (p,s,a,u))
      (M.colorAt r (newSites p.1 (.inl (role B r s.1 j)))) =
    (stage B).empirical s.1 (push (together B loc c p s a u) Prod.snd) r j := by
  rw [← color_row,conditionalWord,push_twice,push_twice,push_twice,together]
  apply congrArg (push _)
  funext x
  change (M.tip ((role B r s.1 j).2,r)
      (expand p.1 x.1.val ((stage B).raw x.2.val) (skip p.1 (role B r s.1 j).1))).2 = _
  rw [tail]
  rfl

theorem visit_panel :
    (M.front (reinsert B next c t (p,s,a,u)).2.1.2
      (conditionalWord B loc c (p,s,a,u))).Near
        (back B s.1 (push (together B loc c p s a u) Prod.snd)) (6*b/H) := by
  intro r f C hc hf _
  change |avg (lottery (Graph.postmark (markedSites p.1 (p.2,c)) s.1.val.2
      (hand B (p.2,c) s.1 u)) r) (fun j =>
        f (push (conditionalWord B loc c (p,s,a,u)) (M.colorAt r j))) -
      avg (uniform (Fin H)) (fun j =>
        f ((stage B).empirical s.1 (push (together B loc c p s a u) Prod.snd) r j))| ≤ C*_
  have hg := vacancy_change s.1.val.2 r p.1 (p.2,c) (hand B (p.2,c) s.1 u)
    ((stage B).numbering s.1 r) (fun j =>
      f (push (conditionalWord B loc c (p,s,a,u)) (M.colorAt r j))) hc (fun _ => hf _)
  simpa only [← read_old,role] using hg

end Slate.Garden
end Response.SATGraph
