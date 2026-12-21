module

public import Response.SATGraph.SingleQuote
public import Response.SATGraph.Sensor
@[expose] public section

/-!
# The multiplier defined by a fresh free port

Everything defining this function belongs to the fixed block, the
test and the two input report laws. No slot count, gallery index or
pin count is a model parameter.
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

variable (u : At b) (a : Color M) (f : UnitTest A) (Y : Panel A)

def order (M : Garden A X D b) (u : At b) (i : Fin (b+b-1)) :=
  !(M.requests u).schedule i

def predictAt :=
  (Stage.addPacket (M.requests u) a).forecast (answerAt u a) f
    (fun z => M.p.w z.2) (M.order u) Y

def forecast (M : Garden A X D b) (c : Bool) (f : UnitTest A) (Y : Panel A) :=
  avg (uniform (Fin b)) fun j =>
    avg (active (push M.q M.tag)) fun a => predictAt (j,c) a f Y

omit [Nonempty A] in
theorem on_base (y : (stage B).Row) (v : Probe.Law ((stage B).Inside y)) :
    predictAt u a f (back B y v) = proposal B u a f y v := by
  refine ((Stage.addPacket (M.requests u) a).forecast_common (answerAt u a) f
    (fun z => M.p.w z.2) (M.order u) (fun _ _ => rfl) ((stage B).empirical y v)).trans ?_
  unfold proposal
  have he : Packet.seen ((stage B).table y) ((stage B).letters y) v =
      fun i (z : Bool × A) => ((stage B).empirical y v z.1 i).w z.2 := by
    funext i z
    exact ((stage B).empirical_eq y v z.1 i z.2).symm
  rw [he]
  rfl

def prediction (M : Garden A X D b) (c : Bool) (f : UnitTest A)
    {C : ℝ} (hC : 0 ≤ C)
    (norm : ∀ z : Fin (b+b-1) → Bool × A, normalizer (fun x => M.p.w x.2) z ≤ C) :
    Panel.Sensor A where
  val := M.forecast c f
  cap := Packet.predictCap (b+b-1) C
  nn := by unfold Packet.predictCap; positivity
  bound Z := abs_avg_bound _ fun j => abs_avg_bound _ fun a =>
    (Stage.addPacket (M.requests (j,c)) a).forecast_size _ _ _
      (M.order (j,c)) (fun x => ⟨M.hp x.2,max_one M.p _⟩) norm hC Z
  shift V W ε hh := by
    unfold forecast
    refine (abs_avg_sub _ _ _).trans ((Probe.mono _ (g:=fun _ =>
      Packet.predictCap (b+b-1) C*ε) ?_).trans_eq (avg_const _ _))
    intro j
    refine (abs_avg_sub _ _ _).trans ((Probe.mono _ (g:=fun _ =>
      Packet.predictCap (b+b-1) C*ε) ?_).trans_eq (avg_const _ _))
    intro a
    exact (Stage.addPacket (M.requests (j,c)) a).forecast_lip _ _ _
      (M.order (j,c)) (fun x => ⟨M.hp x.2,max_one M.p _⟩) norm hC _ _ _ hh


end Slate.Garden
end Response.SATGraph
