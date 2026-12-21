module

public import Response.SATGraph.ObserveSquared
@[expose] public section

/-!
# Entropy from a finite family of response tests

The pointwise score inequality is deterministic. For example it is
enough to pay a bounded score on the compact set where one of finitely
many continuous residuals has modulus bounded away from zero.
-/

open scoped Classical
open Finset Response.ER Response.ER.Probe Response.ER.Pins
noncomputable section
namespace Response.SATGraph
open Real
namespace Slate.Garden
open Bipartite

variable {A D X : Type} [Fintype A] [Fintype X] [Fintype D]
    {z N h n b m : ℕ} [NeZero b] {d q η δ : ℝ}
    {M : Garden A X D b}

open Stage
variable [Nonempty A] [NeZero N] [NeZero (h+b)]
    {δ₀ η₀ c₀ ε K C r ρ θ : ℝ}
    (J : M.Road z N h d δ₀ c₀ η₀)
    (l : M.License (h+b) d ρ θ ε K C r) (T : ℕ)
    (R : M.Runway z N h d q η δ)
    (norm : ∀ w : Fin (b+b-1) → Bool × A, normalizer (fun x => M.p.w x.2) w ≤ C)
    {I : Type}

theorem observe_sum (u : Finset I) (F : I → Reports M.p (h+b) → ℝ) :
    observe J l T (fun Y => ∑ i ∈ u, F i Y) =
      ∑ i ∈ u, observe J l T (F i) := by
  induction u using Finset.induction_on with
  | empty => simp only [sum_empty,observe_const,mul_zero]
  | @insert i u h ih =>
    simp only [sum_insert h]
    rw [observe_add,ih]

variable {κ B₀ : ℝ} (u : Finset I) (c : I → Bool) (f : I → UnitTest A)
    (hk : 0 ≤ κ)
    (pay : ∀ Y, M.functional (h+b) Y ≤ B₀ + κ * ∑ i ∈ u, M.squared (h+b) (c i) (f i) Y)

include R norm hk pay in
theorem tested :
    4*ε^3 * observe J l T (M.functional (h+b)) ≤
      4*ε^3 * (↑(N-z:ℕ) * (T * B₀)) +
      κ * (u.card * (↑(N-z:ℕ) * ceiling A z N b h T d q η δ ε C ρ θ)) := by
  have he := l.scale
  have z₀ := mul_le_mul_of_nonneg_left (observe_le J l T _ _ pay) (by positivity : 0 ≤ 4*ε^3)
  refine z₀.trans ?_
  rw [observe_add,observe_const,observe_scale,observe_sum J l T u
    (fun i => M.squared (h+b) (c i) (f i)),mul_add,mul_left_comm _ κ, mul_sum]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hk)
  rw [← nsmul_eq_mul u.card,← sum_const]
  exact sum_le_sum fun i _ => observe_squared J l T R norm (c i) (f i)

include l R norm hk pay in
theorem two_readings [Nonempty (OpenGraph (Slot N b) h)]
    (hh : h ≤ N*b) (hc : 0 ≤ c₀) :
    4*ε^3 * ((T:ℝ) * avg (M.publicLaw N)
      (fun x => flatCost (M.graphLaw N (N*b-h) h x))) ≤
      4*ε^3 * (↑(N-z:ℕ) * (T * B₀)) +
      κ * (u.card * (↑(N-z:ℕ) * ceiling A z N b h T d q η δ ε C ρ θ)) +
      ↑(N-z:ℕ) * fine A N b h T ε K r C ρ θ +
      4*ε^3 * ((∑ i ∈ Ico z N, fees J T i) + M.ends N h z T c₀) :=
  (ordinary J l T hh hc).trans (add_le_add (add_le_add
    (tested J l T R norm u c f hk pay) le_rfl) le_rfl)


end Slate.Garden
end Response.SATGraph
