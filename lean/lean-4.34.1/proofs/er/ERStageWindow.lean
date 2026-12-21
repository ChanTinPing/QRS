module

public import ERStagePins
public import Response.ERLower.ObservedLedger
@[expose] public section

/-! The two readouts are directional. The repair window decodes the
marked old observation. The enlarged observation decodes the addition
window. The conditional prices are computed on the same initial pool. -/
noncomputable section
namespace Response.ERLower.Macro
open Filter Real Finset Response.ER Response.ER.Profile Response.ER.Probe Response.SATGraph
open scoped Classical Topology

open Response.ER.Pins

variable {X : Type} [Fintype X] (μ : Probe.Law X) {b h : ℕ} (P : Stages X b h) (f : Pins X b h)
    (n : ℕ) (size : b ≤ n*b-h)

theorem read_windows {Y Z : ℕ → Type} [∀ t, Fintype (Y t)] [∀ t, Fintype (Z t)] (T : ℕ)
    (R : ∀ t, Probe.Law (Y t)) (A : ∀ t, Probe.Law (Z t))
    (old : ∀ t, Readout (pinnedTicket μ P f n t size) (R t))
    (fresh : ∀ t, Readout (A t) (withPins μ P f (n+1) t)) :
    ∑ t ∈ range T, pinnedIncrement μ P f n t ≤ (∑ t ∈ range T, (entropy (R t)-entropy (A t))) +
      ∑ t ∈ range T, ((old t).fee + (fresh t).fee) := by
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro t _
  have x := (old t).bound
  rw [pinnedTicket_entropy] at x
  unfold pinnedIncrement
  linarith only [x,(fresh t).bound]

variable {A Z Y S L : Type} [Fintype A] [Fintype Z] [Fintype S] [Fintype L]
    {rev : A → A} {m w H : ℕ} (B : SingleStage rev Z Y S m w H) (p : Probe.Law A)
    [Fintype Y] [Nonempty S] [Nonempty A] [NeZero H]
    {U : Type} [Fintype U] (u : Probe.Law U) (star : U → Fin w → A)
    (layout : L × Bool ≃ Fin w) {ρ p₀ : ℝ} (near : B.NearStock p ρ)
    (hρ : 0 ≤ ρ) (h₀ : 0 < p₀) (hp₀ : ∀ a,p₀ ≤ p.w a)

set_option maxHeartbeats 600000 in
theorem increment_price (T : ℕ) {ε K C r : ℝ}
    (hε : 0 ≤ ε) (hC : 0 ≤ C) (hK : (H:ℝ)^w ≤ K) (hCK : C ≤ K)
    (hc : ∀ z : Fin w → A, Response.SATGraph.normalizer p.w z ≤ C) (hr : 0 < r) :
    let M := fun y => B.physical_window y u star layout
    let R := fun t => announce B.rowLaw (fun y => y.val.1)
      (fun y => (M y).window.repaired (uniform (S×A)) t)
    let F := fun t => announce B.rowLaw (fun y => y.val.1)
      (fun y => (M y).window.bigger (uniform (S×A)) t)
    ∀ (old : ∀ t, Readout (pinnedTicket μ P f n t size) (R t))
      (fresh : ∀ t, Readout (F t) (withPins μ P f (n+1) t)),
      4*ε^3*(∑ t ∈ range T, pinnedIncrement μ P f n t) ≤
        4*ε^3*(B.calibratedPrice p u star layout near hρ h₀ hp₀ T +
          ∑ t ∈ range T, ((old t).fee + (fresh t).fee)) +
        SingleWindowData.rowError H w T ε ((Fintype.card (S×A):ℝ)/H) K r C ρ (ρ/(ρ+p₀)) := by
  intro M R F old fresh
  have pay := B.price_on_true_base p u star layout near hρ h₀ hp₀ T hε hC hK hCK hc hr
  apply (mul_le_mul_of_nonneg_left (read_windows μ P f n size T R F old fresh)
    (by positivity : 0 ≤ 4*ε^3)).trans
  rw [mul_add,mul_add (4*ε^3) (B.calibratedPrice _ _ _ _ _ _ _ _ _)]
  rw [add_right_comm _ _ (SingleWindowData.rowError _ _ _ _ _ _ _ _ _ _)]
  exact add_le_add pay le_rfl

#print axioms increment_price
end Response.ERLower.Macro
