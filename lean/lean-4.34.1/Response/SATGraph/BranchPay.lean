module

public import Response.SATGraph.Landing
public import Response.SATGraph.PanelDrift
public import Response.SATGraph.OfferWeight
public import Response.SATGraph.OpenReport
@[expose] public section

/-!
# A single deleted-base branch, integrated over the visible attachment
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

variable (u : At b) (a : Color M) (f : UnitTest A)

def answerAt (u : At b) (a : Color M) (x : FreshWord M a) :=
  (M.tip u x.val).2

def inspect (y : (stage B).Row) (q : Probe.Law ((stage B).Inside y)) :=
  (Stage.addPacket (M.requests u) a).actual (answerAt u a) f
    ((stage B).table y) ((stage B).letters y) q

variable [NeZero n] (next : Fin (n+1) ↪ Γ) (c : Bool)
    (p : Slot (n+1) b) (s : Film B Γ t) (F : Panel.Sensor A)

def branch :=
  avg (collect B loc (p.2,c) s a) fun i =>
    dial c f F M (reinsert B next c t (p,s,a,i)) (conditionalWord B loc c (p,s,a,i))

theorem branch_pay :
    |branch B loc a f next c p s F -
      inspect B (p.2,c) a f s.1 (castLaw B loc s) * F.val (basePanel B loc s)| ≤
      F.cap * (6*b/H + fluctuation B s.1 (castLaw B loc s) (p.2,c) a) := by
  let w := (p.2,c)
  let q := castLaw B loc s
  let L := issue B w s.1 a
  let G := fun i => F.val (M.front (reinsert B next c t (p,s,a,i)).2.1.2
      (conditionalWord B loc c (p,s,a,i)))
  have h := Offer.multiplier (inCell M.q M.tag a) q L
    (fun z => f.val (push z (answerAt w a)).w) (fun _ => f.bounded _) G
    (F.val (basePanel B loc s)) F.cap (6*b/H) (offset B s.1 q)
    (fun i => F.shift _ _ _ ((visit_panel B loc next c p s a i).trans
      (offset_near B s.1 q (push (together B loc c p s a i) Prod.snd))))
  rw [← offset_mean]
  unfold branch
  simp only [dial]
  change |avg _ (fun i => f.val (push (conditionalWord B loc c (p,s,a,i))
    (M.colorAt c p)).w * G i) - _| ≤ _
  simp only [read_tip]
  exact h


end Slate.Garden
end Response.SATGraph
