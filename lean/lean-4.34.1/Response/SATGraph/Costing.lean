module

public import Response.SATGraph.Empirical
public import Response.SATGraph.Tariff
@[expose] public section

/-!
# Mean of one calibrated channel pair, evaluated on both packets

Neither the packet words nor the two posteriors are sampled separately
in the two experiments. There is one random posterior table *before*
the operation; then the two costs are evaluated on that same table.
-/

open scoped Classical
open Finset Real Response.ER Response.ER.Probe Response.ER.Pins
noncomputable section
namespace Response.SATGraph.Bipartite.Stage

variable {A Z X D Y L R J : Type} [Fintype A] [Fintype Z] [Fintype X] [Fintype D]
    [Fintype Y] [Fintype L] [Fintype R] {m h H b : ℕ}
    (B : Stage A Z Y L R m h H)

variable [NeZero H]

abbrev Reports (p : Probe.Law A) (H : ℕ) [NeZero H] :=
  Bool → Centered (uniform (Fin H)) p

def entry {p : Probe.Law A} (Γ : Reports p H) (i : Fin H) (a : Bool × A) :=
  ((Γ a.1).row i).w a.2

def addPacket (C : Batch A X D h) (a : C.Part) : Packet (Bool × A) (C.New a) h :=
  ⟨inCell C.μ C.tag a,fun u => flip ∘ C.word u.val⟩

def pairPacket (p : Probe.Law A) (layout : Fin b × Bool ≃ Fin h) :
    Packet (Bool × A) (Fin b → A) h :=
  ⟨iid p (Fin b),fun v => flip ∘ Pairing.asks flip (request v) ∘ layout.symm⟩

def rates (p : Probe.Law A) (C : Batch A X D h) (layout : Fin b × Bool ≃ Fin h)
    (Γ : Reports p H) :=
  avg (active (push C.μ C.tag)) fun a =>
    (addPacket C a).readCost (fun x => p.w x.2) (entry Γ) -
      (pairPacket p layout).readCost (fun x => p.w x.2) (entry Γ)

variable {ρ θ : ℝ} (v : B.Cover ρ θ) (test : J → Z → Bool) [Fintype J]
    (μ : Probe.Law J) (T : ℕ)

def readings (y : B.Row) (j : J) := truth (fun w : B.Inside y => test j (B.raw w.val))

def exposure (F : Reports B.p H → ℝ) :=
  avg (active (push B.prior B.publicRow)) fun y =>
    scan μ (B.readings test y) (fun u => F (B.centered y u v)) T (inCell B.prior B.publicRow y)

variable {U : Type} [Fintype U] (P : Packet (Bool × A) U h)
    {K C r ε : ℝ}

omit [Fintype J] in
theorem shift_table (y : B.Row) (u : Probe.Law (B.Inside y))
    (hp : ∀ a, 0 < B.p.w a) (hc : ∀ z : Fin h → Bool × A, normalizer B.power z ≤ C)
    (hr : 0 < r) :
    |(B.table y).score (B.letters y) P B.power u -
      P.readCost B.power (entry (B.centered y u v))| ≤ recost h r C θ := by
  let W (i : Fin H) (a : Bool × A) := prob u ((B.table y).tests (B.letters y) (i,a))
  have hw : rowBound W := by
    rintro i ⟨s,a⟩
    unfold W
    rw [← empirical_eq]
    exact ⟨(B.empirical y u s i).nonneg a,max_one (B.empirical y u s i) a⟩
  have hg : rowBound (entry (B.centered y u v)) :=
    fun i a => ⟨Probe.Law.nonneg ((B.centered y u v a.1).row i) a.2,max_one ((B.centered y u v a.1).row i) a.2⟩
  change |P.readCost B.power W - P.readCost B.power (entry (B.centered y u v))| ≤ _
  exact P.cost_change (p:=B.power) (P:=W) (Q:=entry (B.centered y u v)) (fun a => ⟨hp a.2,max_one B.p a.2⟩) hc hw hg
    (fun i a => B.close y u v a i) hr

theorem shift_scan (y : B.Row) (q : Probe.Law (B.Inside y))
    (hp : ∀ a, 0 < B.p.w a) (hc : ∀ z : Fin h → Bool × A, normalizer B.power z ≤ C)
    (hr : 0 < r) :
    |scan μ (B.readings test y) ((B.table y).score (B.letters y) P B.power) T q -
      scan μ (B.readings test y) (fun u => P.readCost B.power (entry (B.centered y u v))) T q| ≤
      T * recost h r C θ := by
  refine (abs_scan _ _ _ _ _ _).trans ?_
  rw [← scan_const μ (B.readings test y) T q]
  exact scan_mono _ _ _ _ _ _ (fun u => B.shift_table v P y u hp hc hr)

include v in
omit [Fintype J] in
theorem charge_cap (y : B.Row) (q : Probe.Law (B.Inside y))
    (hC : 0 ≤ C) (hc : ∀ z : Fin h → Bool × A, normalizer B.power z ≤ C)
    (he : 0 ≤ ε) {d : ℝ} (hd : 0 ≤ d) :
    (B.table y).charge (B.letters y) P q B.power T ε d K r ≤
      tariff (Fintype.card (Fin H)) h T ε d K r C ρ :=
  (B.table y).packet_tariff (B.letters y) P q B.power
    (fun w a => B.ready y v.near a w) hC hc he hd


end Response.SATGraph.Bipartite.Stage
