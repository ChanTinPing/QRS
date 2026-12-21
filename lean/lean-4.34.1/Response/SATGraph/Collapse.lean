module

public import Response.SATGraph.Costing
@[expose] public section

/-!
# Removing the auxiliary posterior instruments from the price

The difference of the two rates is averaged on the same posterior. The
new public mark is subsequently averaged inside the rate functional.
-/

open scoped Classical
open Finset Real Response.ER Response.ER.Probe Response.ER.Pins
noncomputable section
namespace Response.SATGraph.Bipartite.Stage

variable {A Z X D Y L R J : Type} [Fintype A] [Fintype Z] [Fintype X] [Fintype D]
    [Fintype Y] [Fintype L] [Fintype R] {m h H b : ℕ}
    (B : Stage A Z Y L R m h H)

variable [NeZero H] (C : Batch A X D h) (layout : Fin b × Bool ≃ Fin h)
    {ρ θ : ℝ} (v : B.Cover ρ θ) (test : J → Z → Bool) [Fintype J]
    (μ : Probe.Law J) (T : ℕ) {K c r ε : ℝ}


def trial (y : B.Row) (a : C.Part) :=
  scan μ (B.readings test y)
    (fun u =>
      (addPacket C a).readCost B.power (entry (B.centered y u v)) -
      (pairPacket B.p layout).readCost B.power (entry (B.centered y u v))) T
    (inCell B.prior B.publicRow y)

def tollError (H h T : ℕ) (ε D K r c ρ θ : ℝ) :=
  2 * tariff H h T ε D K r c ρ + 4*ε^3 * (2*T*recost h r c θ)

theorem compare_one (a : C.Part) (y : B.Row)
    (hp : ∀ a, 0 < B.p.w a) (hC : 0 ≤ c) (hc : ∀ z : Fin h → Bool × A, normalizer B.power z ≤ c)
    (hr : 0 < r) (he : 0 ≤ ε) {d : ℝ} (hd : 0 ≤ d) :
    (B.frame C layout test y a).bill μ B.power T ε d K r ≤
      4*ε^3 * B.trial C layout v test μ T y a +
      tollError (Fintype.card (Fin H)) h T ε d K r c ρ θ := by
  let q := inCell B.prior B.publicRow y
  let P := addPacket C a
  let Q := pairPacket B.p layout
  have ha := abs_le.mp (B.shift_scan v test μ T P y q hp hc hr)
  have hb := abs_le.mp (B.shift_scan v test μ T Q y q hp hc hr)
  have h₁ := B.charge_cap (K:=K) (r:=r) v T P y q hC hc he hd
  have h₂ := B.charge_cap (K:=K) (r:=r) v T Q y q hC hc he hd
  have hz : 0 ≤ 4 * ε^3 := by positivity
  let sc (U : Type) [Fintype U] (F : Packet (Bool × A) U h) :=
    scan μ (B.readings test y) ((B.table y).score (B.letters y) F B.power) T q
  let ch (U : Type) [Fintype U] (F : Packet (Bool × A) U h) :=
    (B.table y).charge (B.letters y) F q B.power T ε d K r
  change 4*ε^3 * (sc _ P - sc _ Q) + ch _ P + ch _ Q ≤ _
  unfold trial tollError
  rw [scan_sub]
  unfold sc ch P Q q at *
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left ha.2 hz,mul_le_mul_of_nonneg_left hb.1 hz]

theorem trial_mean :
    avg (B.indices C) (fun z => B.trial C layout v test μ T z.2 z.1) =
      B.exposure v test μ T (rates B.p C layout) := by
  simp only [indices,cross,avg_joint,trial,exposure,rates]
  rw [Probe.swap]
  apply congrArg (avg _)
  funext y
  rw [scan_avg]
  rfl

theorem charges_le (hp : ∀ a, 0 < B.p.w a) (hC : 0 ≤ c)
    (hc : ∀ z : Fin h → Bool × A, normalizer B.power z ≤ c)
    (hr : 0 < r) (he : 0 ≤ ε) :
    B.charges C layout test μ T ε K r ≤
      4*ε^3 * B.exposure v test μ T (rates B.p C layout) +
        tollError H h T ε ((Fintype.card J:ℝ) / H) K r c ρ θ := by
  have hu := Probe.mono (B.indices C) (fun z =>
    B.compare_one (d:=(Fintype.card J:ℝ)/Fintype.card (Fin H)) (K:=K)
      C layout v test μ T z.1 z.2 hp hC hc hr he (by positivity))
  rw [Probe.add,Probe.scale,avg_const,trial_mean,Fintype.card_fin] at hu
  simpa only [charges,rooms,Fintype.card_fin] using hu


end Response.SATGraph.Bipartite.Stage
