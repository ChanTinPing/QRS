module

public import Response.SATGraph.WeakPacket
public import Response.SATGraph.TwoReadings
@[expose] public section

/-!
# An exact compact formulation of both readings

The empirical approximation below is an equality for every positive
number of holes. Compactness is used only after both identifications.
-/
open scoped Classical Topology BoundedContinuousFunction
open Finset Response.ER Response.ER.Probe MeasureTheory
noncomputable section
namespace Response.SATGraph

variable {A : Type} [Fintype A]

namespace Slate.Garden
open Bipartite Bipartite.Stage

variable {D X : Type} [Fintype X] [Fintype D] {b H : ℕ}
    [NeZero b] [NeZero H] (M : Garden A X D b)

def weakScore (v : ReportLaw A) :=
  avg (active (push M.q M.tag)) fun a =>
    (addPacket M.extra a).weakCost M.p (fun i => !M.extra.schedule i) v -
      (pairPacket M.p (layout b)).weakCost M.p (fun i => ((layout b).symm i).2) v

def weakUpdate (c : Bool) (f : UnitTest A) (v : ReportLaw A) :=
  avg (uniform (Fin b)) fun j =>
    avg (active (push M.q M.tag)) fun a =>
      (addPacket (M.requests (j,c)) a).weakPrediction M.p (M.order (j,c))
        (answerAt (j,c) a) f v

def difference (i : Bool × UnitTest A) (v : ReportLaw A) :=
  ReportLaw.test v i.1 i.2 - M.weakUpdate i.1 i.2 v

def Fixed (v : ReportLaw A) :=
  ∀ c f, ReportLaw.test v c f = M.weakUpdate c f v

def ScoreBelow (B : ℝ) :=
  ∀ v, ReportLaw.Bary M.p v → M.Fixed v → M.weakScore v < B

omit [NeZero b] in
theorem continuous_score : Continuous M.weakScore := by
  refine continuous_avg _ (fun a v =>
    (addPacket M.extra a).weakCost M.p (fun i => !M.extra.schedule i) v -
      (pairPacket M.p (layout b)).weakCost M.p (fun i => ((layout b).symm i).2) v)
    (fun a => ?_)
  exact (Packet.weakCost_continuous _ _ _).sub (Packet.weakCost_continuous _ _ _)

theorem continuous_difference (i : Bool × UnitTest A) : Continuous (M.difference i) := by
  refine (ReportLaw.continuous_test _ _).sub ?_
  let F := fun j a => (addPacket (M.requests (j,i.1)) a).weakPrediction M.p (M.order (j,i.1))
        (answerAt (j,i.1) a) i.2
  exact continuous_avg _ (fun j v => avg (active (push M.q M.tag)) (fun a => F j a v))
    fun j => continuous_avg _ (F j) fun a => Packet.weakPrediction_continuous _ _ _ _ _ M.hp

omit [NeZero b] in
theorem score_read (Y : Reports M.p H) :
    M.weakScore (ReportLaw.ofReports Y) = M.functional H Y := by
  unfold weakScore functional rates
  refine congrArg (avg (active (push M.q M.tag))) (funext fun a => ?_)
  rw [Packet.weakCost_read _ _ _ Y (fun u i => congrArg Bool.not (M.extra.times u.val i)),
    Packet.weakCost_read _ _ _ Y (fun u i => ?_)]
  exact congrArg Prod.fst (ask_label u ((layout b).symm i).1 ((layout b).symm i).2)

theorem difference_read (i : Bool × UnitTest A) (Y : Reports M.p H) :
    M.difference i (ReportLaw.ofReports Y) = M.residual i.1 i.2 (Panel.center Y) := by
  unfold difference residual weakUpdate forecast
  rw [ReportLaw.test_read]
  refine congrArg (_ - ·) (congrArg (avg (uniform (Fin b))) (funext fun j => ?_))
  refine congrArg (avg (active (push M.q M.tag))) (funext fun a => ?_)
  exact Packet.weakPrediction_read _ _ _ _ _ M.hp _


end Slate.Garden
end Response.SATGraph
