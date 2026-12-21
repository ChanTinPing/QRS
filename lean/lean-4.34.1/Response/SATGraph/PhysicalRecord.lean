module

public import Response.SATGraph.OneRecord
public import Response.SATGraph.WeakGarden
@[expose] public section

/-!
# The actual record in a bipartite growth window

This instantiates the same-reader theorem on the entire compact
space of calibrated reports. In particular there is a *single*
positive reading of those reports for all tests and the entropy.
-/

open scoped Classical Topology
open Finset Filter Response.ER Response.ER.Probe Response.SATModel
noncomputable section
namespace Response.SATGraph

namespace Slate.Garden
open Bipartite Bipartite.Stage


variable {A D X : Type} [Fintype A] [Fintype X] [Fintype D]
    {z N h n b m : ℕ} [NeZero b] [NeZero N] [NeZero (h+b)] [Nonempty A]
    {M : Garden A X D b}
    {d q η δ δ₀ η₀ c₀ ε K C r ρ θ : ℝ}
    (J : M.Road z N h d δ₀ c₀ η₀)
    (l : M.License (h+b) d ρ θ ε K C r) (T : ℕ)

def recording : OneRecord {v | ReportLaw.Bary M.p v} where
  read F := 4*ε^3 * observe J l T (fun Y => F (ReportLaw.ofReports Y))
  mono F G hfg := by
    have he := l.scale
    exact mul_le_mul_of_nonneg_left
      (observe_le J l T _ _ (fun Y => hfg _ (ReportLaw.reports_bary Y))) (by positivity)
  add F G := by
    rw [observe_add J l T (fun Y => F (ReportLaw.ofReports Y))
      (fun Y => G (ReportLaw.ofReports Y)), mul_add]
  scale a F := by
    rw [observe_scale J l T (fun Y => F (ReportLaw.ofReports Y)) a, mul_left_comm]

theorem recorded_mass :
    (recording J l T).mass = 4*ε^3 * (↑(N-z:ℕ) * T) := by
  simp only [OneRecord.mass,recording,observe_const,mul_one]

theorem recorded_effect (i : Bool × UnitTest A)
    (R : M.Runway z N h d q η δ)
    (norm : ∀ w : Fin (b+b-1) → Bool × A, normalizer (fun x => M.p.w x.2) w ≤ C) :
    (recording J l T).read (fun v => (M.difference i v)^2) ≤
      ↑(N-z:ℕ) * ceiling A z N b h T d q η δ ε C ρ θ := by
  simp only [recording,M.difference_read]
  exact observe_squared J l T R norm i.1 i.2

theorem recorded_bill [Nonempty (OpenGraph (Slot N b) h)]
    (hh : h ≤ N*b) (hc : 0 ≤ c₀) :
    4*ε^3 * ((T:ℝ)*avg (M.publicLaw N) (fun x => flatCost (M.graphLaw N (N*b-h) h x)))
      ≤ (recording J l T).read M.weakScore +
        (↑(N-z:ℕ) * fine A N b h T ε K r C ρ θ +
        4*ε^3 * ((∑ i ∈ Ico z N, fees J T i) + M.ends N h z T c₀)) := by
  simp only [recording,M.score_read, ← add_assoc]
  exact ordinary J l T hh hc

end Slate.Garden

end Response.SATGraph
