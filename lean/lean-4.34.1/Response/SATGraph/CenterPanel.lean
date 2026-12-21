module

public import Response.SATGraph.WholeTray
@[expose] public section

/-!
# Recenter the two empirical distributions once

We must use the same table, on the same old gallery, as the entropy
calculation. The corrected table does not redraw a hidden word.
-/
open scoped Classical
open Finset Response.ER Response.ER.Probe Response.ER.Pins
noncomputable section
namespace Response.SATGraph

def Panel.center {A : Type} [Fintype A] {H : ℕ} [NeZero H] {p : Probe.Law A}
    (reports : Bipartite.Stage.Reports p H) :=
  Panel.common (uniform (Fin H)) fun s => (reports s).row


namespace Slate.Garden
open Bipartite
open scoped Slate.SlotEquality

variable {A D X Γ : Type} [Fintype A] [Fintype X] [Fintype D]
    {n b m H t : ℕ} [NeZero b] [NeZero H] {d : ℝ}
    {M : Garden A X D b} (B : M.Safe n m H d)
    [Fintype Γ] [Nonempty Γ] [Nonempty A] (loc : Fin n ↪ Γ)

variable {θ ρ : ℝ} (v : (stage B).Cover ρ θ) (F : Panel.Sensor A)

omit [Nonempty A] [NeZero b] in
theorem center_distance (y : (stage B).Row) (r : Probe.Law ((stage B).Inside y)) :
    (back B y r).Near (Panel.center ((stage B).centered y r v)) (Fintype.card A*θ) := by
  apply Panel.near_rows
  intro s
  refine (Probe.mono _ (g:=fun _ => Fintype.card A*θ) ?_).trans_eq (avg_const _ _)
  intro i
  refine (sum_le_sum (g:=fun _ => θ) (fun a _ =>
    Centered.distance _ _ _ _ ((stage B).room_at y r v s) i a)).trans_eq ?_
  simp

theorem center_price (T : ℕ) :
    (stage B).exposure v (M.test loc) (uniform _) T (fun y => F.val (Panel.center y))
    ≤ tally B loc T F.val + T*(F.cap*(Fintype.card A*θ)) := by
  rw [← Stage.panel_scan,tally]
  have h (t : ℕ) :
      avg (gallery B loc t) (fun s =>
        F.val (Panel.center ((stage B).panel (M.test loc) (uniform _) v s))) ≤
      avg (gallery B loc t) (fun s => F.val (basePanel B loc s)) +
        F.cap*(Fintype.card A*θ) := by
    rw [← avg_const (gallery B loc t) (F.cap*_),← Probe.add]
    apply Probe.mono
    intro s
    rw [add_comm (F.val _),← sub_le_iff_le_add]
    exact (le_abs_self _).trans (F.shift _ _ _
      (center_distance B v s.1 (castLaw B loc s)).symm)
  refine (sum_le_sum (s:=range T) (fun t _ => h t)).trans_eq ?_
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul]

end Slate.Garden
end Response.SATGraph
