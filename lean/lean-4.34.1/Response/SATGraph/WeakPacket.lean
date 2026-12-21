module

public import Response.SATGraph.WeakRead
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
@[expose] public section

/-! The score and the punctured response use one reference product
of report laws. Continuity of the punctured response is for its raw
mass-weighted value; no continuity of normalisation at zero is used. -/

open scoped Classical Topology BoundedContinuousFunction
open Finset Response.ER Response.ER.Probe MeasureTheory
noncomputable section
namespace Response.SATGraph

variable {A : Type} [Fintype A]

namespace Packet
open Bipartite.Stage
variable {U : Type} [Fintype U] {k H : ℕ} [NeZero H]
    (P : Packet (Bool × A) U k) (p : Probe.Law A)
    (s : Fin k → Bool) (g : U → A) (f : UnitTest A)

def scalar (y : Fin k → SimplexRow A) :=
  avg P.law fun u => normalizer (fun z => p.w z.2) (P.request u) *
    ∏ i, (y i).val (P.request u i).2

theorem scalar_continuous : Continuous (P.scalar p) := by
  refine continuous_avg P.law (fun u (y : Fin k → SimplexRow A) => normalizer (fun z => p.w z.2) (P.request u) *
    ∏ i, (y i).val (P.request u i).2) (fun u => continuous_const.mul ?_)
  exact continuous_finsetProd (Finset.univ : Finset (Fin k)) fun i _ =>
    (SimplexRow.continuous_at (P.request u i).2).comp (continuous_apply i)

def weakCost (v : ReportLaw A) := ReportLaw.draw v s (fun y => cash (P.scalar p y))

theorem weakCost_continuous : Continuous (P.weakCost p s) :=
  ReportLaw.continuous_draw s (Real.continuous_mul_log.comp (P.scalar_continuous p))

theorem weakCost_read (Y : Reports p H) (hs : ∀ u i, (P.request u i).1 = s i) :
    P.weakCost p s (ReportLaw.ofReports Y) = P.readCost (fun z => p.w z.2) (entry Y) := by
  unfold weakCost readCost
  rw [ReportLaw.tuple_read Y s (f:=fun y => cash (P.scalar p y)) (Real.continuous_mul_log.comp (P.scalar_continuous p)),
    uniform_iid]
  simp only [scalar,density,entry,SimplexRow.ofLaw,monoTest,hs]

def weighted (y : Fin k → SimplexRow A) :=
  P.payout g f (fun z => p.w z.2) fun i => SimplexRow.law (y i)

variable (hp : ∀ a, 0 < p.w a)

include hp in
theorem weighted_continuous : Continuous (P.weighted p g f) := by
  obtain ⟨C,hC⟩ := (Set.finite_range (normalizer (fun z : Bool × A => p.w z.2)
    (k:=k))).bddAbove
  have norm : ∀ w : Fin k → Bool × A, normalizer (fun z => p.w z.2) w ≤ C :=
    fun w => hC ⟨w,rfl⟩
  refine continuous_by_cost (fun x y : Fin k → SimplexRow A =>
    3*C*(∑ i, ∑ a, |(x i).val a - (y i).val a|)) ?_ ?_ ?_
  · intro x
    have hc : Continuous (fun y : Fin k → SimplexRow A =>
        ∑ i : Fin k, ∑ a : A, |(y i).val a - (x i).val a|) :=
      continuous_finsetSum Finset.univ fun i _ => continuous_finsetSum Finset.univ fun a _ =>
        (((SimplexRow.continuous_at a).comp (continuous_apply i)).sub continuous_const).abs
    exact continuous_const.mul hc
  · intro x; simp
  · exact fun x y => P.payout_lip g f _ (fun z => ⟨hp _,max_one p _⟩) norm
      (fun i => SimplexRow.law (x i)) (fun i => SimplexRow.law (y i))

def weakPrediction (v : ReportLaw A) := ReportLaw.draw v s (P.weighted p g f)

include hp in
theorem weakPrediction_continuous : Continuous (P.weakPrediction p s g f) :=
  ReportLaw.continuous_draw s (P.weighted_continuous p g f hp)

include hp in
theorem weakPrediction_read (Y : Reports p H) :
    P.weakPrediction p s g f (ReportLaw.ofReports Y) =
    P.forecast g f (fun z => p.w z.2) s (Panel.center Y) := by
  unfold weakPrediction forecast Panel.center
  rw [ReportLaw.tuple_read Y s (P.weighted_continuous p g f hp),Panel.draw_common]
  rfl

end Packet
end Response.SATGraph
