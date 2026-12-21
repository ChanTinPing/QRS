module

public import Response.SATGraph.BranchPay
public import Response.SATGraph.DriftInvoice
@[expose] public section

/-!
# A single common charge at each old gallery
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
    (y : (stage B).Row) {ρ ε C : ℝ} {T : ℕ}

def proposal (q : Probe.Law ((stage B).Inside y)) :=
  (Stage.addPacket (M.requests u) a).predict (answerAt u a) f
    (stage B).power (Packet.seen ((stage B).table y) ((stage B).letters y) q)

def premium (q : Probe.Law ((stage B).Inside y)) :=
  fluctuation B y q u a + |inspect B u a f y q - proposal B u a f y q|

def quoteFee (A Γ : Type) [Fintype A] [Fintype Γ] (H b T : ℕ) (ε C ρ : ℝ) :=
  responseBill (Fintype.card (Bool × A)) H (b+b-1) T ε
    ((Fintype.card (Addr Γ A b):ℝ)/H) C ρ

theorem premium_price (near : (stage B).Near ρ) (hC : 0 ≤ C)
    (norm : ∀ z : Fin (b+b-1) → Bool × A, normalizer (stage B).power z ≤ C)
    (he : 0 ≤ ε) :
    4*ε^3 * scan (uniform _) ((stage B).readings (M.test loc) y) (premium B u a f y) T
      (inCell (stage B).prior (stage B).publicRow y) ≤ quoteFee A Γ H b T ε C ρ := by
  let P := Stage.addPacket (M.requests u) a
  have h := P.response_le (T:=T) ((stage B).table y) ((stage B).letters y)
    (inCell (stage B).prior (stage B).publicRow y) (stage B).power (answerAt u a) f
    ((stage B).frame_cover M.extra (layout b) (M.test loc) (lookup loc) (M.read_slot loc) y a)
    (fun w z => (stage B).ready y near z w)
    (fun z => ⟨M.hp z.2,max_one M.p z.2⟩) hC norm he (by positivity)
  rw [Fintype.card_fin] at h
  exact h

theorem premium_trace (near : (stage B).Near ρ) (hC : 0 ≤ C)
    (norm : ∀ z : Fin (b+b-1) → Bool × A, normalizer (stage B).power z ≤ C)
    (he : 0 ≤ ε) :
    4*ε^3 * (∑ t ∈ range T, avg (gallery B loc t)
      (fun s => premium B u a f s.1 (castLaw B loc s))) ≤ quoteFee A Γ H b T ε C ρ := by
  let Q := active (push (stage B).prior (stage B).publicRow)
  simp only [gallery,castLaw,Stage.snapshot,avg_joint,Stage.lastLaw]
  rw [← Probe.avg_sum,← Probe.scale]
  refine (Probe.mono Q (g:=fun _ => quoteFee A Γ H b T ε C ρ) ?_).trans_eq (avg_const _ _)
  intro y
  refine le_trans (le_of_eq ?_) (premium_price (T:=T) B loc u a f y near hC norm he)
  exact congrArg (fun z => 4*ε^3*z) (scan_transcripts
    (inCell (stage B).prior (stage B).publicRow y)
    (uniform _) ((stage B).readings (M.test loc) y) (premium B u a f y) T)


end Slate.Garden
end Response.SATGraph
