module

public import Response.Regular.NearPayment
@[expose] public section

open Finset Real Filter Topology Response.ER.Warning
noncomputable section
namespace Response.Regular

/-- The tolerance and threshold precede all choices of network, tapes and centres. -/
theorem uniform_near (C : Type) [Fintype C] [DecidableEq C] {ε : ℝ} (he : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ N : ℕ in atTop,
    ∀ {V S : Type} [Fintype V] [DecidableEq V] [Fintype S] (G : Net S V)
      {bad : Finset S} {g r a : ℕ} {δ : ℝ}, Fintype.card V = N →
      0 < g → G.locallySparse bad g → δ ≤ 0.001 →
      ((2*r+a:ℕ):ℝ) ≤ ρ*N → ((bad.card+Fintype.card S/g:ℕ):ℝ) ≤ ρ*N →
      ∀ (u : Finset (S → Option C)) (s : Finset ((S → Option C) × (S → Option C)))
        (H : (S → Option C) → V → Option C),
        (∀ m ∈ u, G.Valid m (H m)) →
        (∀ m ∈ u, upperHard (Fintype.card C) δ (H m)) →
        (∀ m ∈ u, NoLargeChanges G m (H m) (Fintype.card C) δ r) →
        (∀ p ∈ s, p.1 ∈ u ∧ p.2 ∈ u) →
        (∀ p ∈ s, (hardVertices (H p.2)).card ≤ (hardVertices (H p.1)).card + a) →
        (∀ p ∈ s, RowNear δ (hardOverlap (Fintype.card C) (H p.1) (H p.2))) →
        (s.card:ℝ) ≤ u.card * exp (ε*N) := by
  obtain ⟨t,ρ,p,l,h,w⟩ := near_scales he (Fintype.card C)
  refine ⟨ρ,h,?_⟩
  have z := (tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop
    (show 0 < ε/2 by positivity)
  filter_upwards [z.eventually (eventually_ge_atTop
    (log (Fintype.card (Equiv.Perm C))))] with N pay
  intro V S _ _ _ G bad g r a δ card hg hs hd hm hb u s H valid mass expan sub size near
  subst N
  exact near_payment p l w hm hb (by positivity) pay (Nat.cast_nonneg _)
    (near_pairs G hg hs hd u s H valid mass expan sub size near p l)

end Response.Regular
