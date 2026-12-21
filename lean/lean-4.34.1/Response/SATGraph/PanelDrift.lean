module

public import Response.SATGraph.FrontPanel
@[expose] public section

/-!
# Returning the empirical multiplier to the base row

The price is one posterior drift for each symbol, summed *after*
averaging a physical position. This is the quantity supported by the
global pin estimate, with no product of the covering constants.
-/
open scoped Classical
open Finset Response.ER Response.ER.Probe Response.ER.Pins
noncomputable section
namespace Response.SATGraph
theorem side_all {A W : Type} [Fintype A] [Fintype W] (q : Probe.Law W)
    (f : Bool × A → W → ℝ) (s : Bool) :
    avg q (fun w => ∑ a, |f (s,a) w|) ≤ ∑ a : Bool × A, avg q (fun w => |f a w|) := by
  rw [Probe.avg_sum,Fintype.sum_prod_type]
  apply single_le_sum _ (mem_univ s)
  exact fun _ _ => sum_nonneg (fun _ _ => Probe.nonneg _ (fun _ => abs_nonneg _))

namespace Slate.Garden
open Bipartite
open scoped Slate.SlotEquality

variable {A D X Γ : Type} [Fintype A] [Fintype X] [Fintype D]
    {n b m H t : ℕ} [NeZero b] [NeZero H] {d : ℝ}
    {M : Garden A X D b} (B : M.Safe n m H d)
    [Fintype Γ] [Nonempty Γ] [Nonempty A] (loc : Fin n ↪ Γ)

variable (y : (stage B).Row) (q : Probe.Law ((stage B).Inside y))

def offset (r : Probe.Law ((stage B).Inside y)) :=
  ∑ a : Bool × A, avg (uniform (Fin H)) fun i =>
    |prob r (((stage B).table y).tests ((stage B).letters y) (i,a)) -
      prob q (((stage B).table y).tests ((stage B).letters y) (i,a))|

omit [Nonempty A] [NeZero b] in
theorem offset_near (r : Probe.Law ((stage B).Inside y)) :
    (back B y r).Near (back B y q) (offset B y q r) := by
  apply Panel.near_rows
  intro s
  simp only [Stage.empirical_eq]
  exact side_all (uniform (Fin H)) (fun a i =>
    prob r (((stage B).table y).tests ((stage B).letters y) (i,a)) -
    prob q (((stage B).table y).tests ((stage B).letters y) (i,a))) s

variable (u : At b) (a : Color M)

def bids := Offer.right (inCell M.q M.tag a) (issue B u y a)

def fluctuation :=
  ∑ z : Bool × A, avg (uniform (Fin H)) fun i =>
    drift q (bids B y u a) (((stage B).table y).tests ((stage B).letters y) (i,z))

omit [Nonempty A] in
theorem offset_mean :
    avg (mix q (bids B y u a)) (fun i =>
      offset B y q (posterior q (bids B y u a) i)) =
    fluctuation B y q u a := by
  unfold offset fluctuation
  rw [Probe.avg_sum]
  apply sum_congr rfl
  intro z _
  rw [Probe.swap]
  rfl


end Slate.Garden
end Response.SATGraph
