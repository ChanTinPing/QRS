module

public import Response.SATGraph.FinitePenalty
public import Response.SATGraph.WeakGarden
@[expose] public section

/-!
# The finite graph bound from fixed channels

The penalty constant is chosen once for the tested channel inequality,
before any volume, amount of pinning, or inventory width is specified.
The score comparison needs only the exactly calibrated fixed channels.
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

variable {B : ℝ}

theorem certificate (below : M.ScoreBelow B) :
    ∃ (u : Finset (Bool × UnitTest A)) (κ : ℝ), 0 ≤ κ ∧
      ∀ H : ℕ, ∀ [NeZero H], ∀ Y : Reports M.p H,
        M.functional H Y ≤ B + κ * ∑ i ∈ u, M.squared H i.1 i.2 Y := by
  obtain ⟨u,κ,hκ,h⟩ := finite_penalty M.continuous_score M.continuous_difference
    (ReportLaw.compact_bary M.p) (B:=B) (fun v hv h => below v hv
      (fun c f => sub_eq_zero.mp (h (c,f))))
  refine ⟨u,κ,hκ,?_⟩
  intro m _ Y
  have hY := h _ (ReportLaw.reports_bary Y)
  simp only [M.score_read,M.difference_read] at hY
  exact hY

variable [Nonempty A]

theorem channel_bound (below : M.ScoreBelow B) :
    ∃ κ : ℝ, 0 ≤ κ ∧
    ∀ {N z h T : ℕ} [NeZero N] [NeZero (h+b)] [Nonempty (OpenGraph (Slot N b) h)]
      {d q η δ ε K r C ρ θ δ₀ c₀ η₀ : ℝ}
      (J : M.Road z N h d δ₀ c₀ η₀)
      (_ : M.License (h+b) d ρ θ ε K C r)
      (_ : M.Runway z N h d q η δ)
      (_ : ∀ w : Fin (b+b-1) → Bool × A, normalizer (fun x => M.p.w x.2) w ≤ C)
      (_ : h ≤ N*b) (_ : 0 ≤ c₀),
      4*ε^3 * ((T:ℝ) * avg (M.publicLaw N)
        (fun x => flatCost (M.graphLaw N (N*b-h) h x))) ≤
      4*ε^3 * (↑(N-z:ℕ) * (T * B)) +
      κ * (↑(N-z:ℕ) * ceiling A z N b h T d q η δ ε C ρ θ) +
      ↑(N-z:ℕ) * fine A N b h T ε K r C ρ θ +
      4*ε^3 * ((∑ i ∈ Ico z N, fees J T i) + M.ends N h z T c₀) := by
  obtain ⟨u,κ,hκ,hcert⟩ := M.certificate below
  refine ⟨κ*u.card,by positivity,?_⟩
  intro N z h T _ _ _ d q η δ ε K r C ρ θ δ₀ c₀ η₀ J l R norm hh hc
  rw [mul_assoc κ]
  exact two_readings J l T R norm u Prod.fst Prod.snd hκ (hcert _) hh hc


end Slate.Garden
end Response.SATGraph
