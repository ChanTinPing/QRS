module

public import Response.Regular.TypicalTapes
@[expose] public section

open Finset Real Response.ER.Warning
open scoped Classical
noncomputable section
namespace Response.Regular
variable {Ω S V C : Type} [Fintype C] [LinearOrder C] [Fintype V] [DecidableEq V] {d : ℕ}

theorem expansion_bound {G : Ω → Net S V} {m : Ω → S → Option C} {h : Ω → V → Option C}
    (T : Ω → V × Fin d ≃ S) {t : Finset Ω} {μ : Ω → ℝ}
    (nn : ∀ ω ∈ t, 0 ≤ μ ω)
    (ht : ∀ ω ∈ t, ∀ p, (G ω).src (T ω p) = p.1)
    (valid : ∀ ω ∈ t, (G ω).Valid (m ω) (h ω))
    {A B p R Q δ J : ℝ}
    (hp : 0 ≤ p) (u : 0 ≤ 1 - Fintype.card C*p)
    (q : 0 ≤ 1 - 2*p) (hz : 0 < Z p (Fintype.card C) d)
    (cap : 1 - Fintype.card C*p + p ≤ (1-2*p)*R)
    (star : (1-2*p)^d / Z p (Fintype.card C) d ≤ B)
    (hr : 0 < R) (hq : 0 < Q) (hj : 0 ≤ J)
    (ha : 0 < A) (hn : 0 < (Fintype.card V:ℝ))
    (hk : 1 ≤ (Fintype.card C:ℝ)) (hv : 6 * δ * A ≤ 1/2)
    (site : B*(Fintype.card C:ℝ)^3 ≤ A)
    (edge : 2 * (R^2 * Q) * d^2 * Fintype.card V ≤ A * Fintype.card C * log (Fintype.card C))
    (large : 32*exp 2*A^2 ≤ log (Fintype.card C))
    (typ : TypicalTapes t μ G T m p J Q) (r : ℕ) :
    eventWeight t μ (fun ω => ¬ NoLargeChanges (G ω) (m ω) (h ω) (Fintype.card C) δ r)
      ≤ J * ((1/2:ℝ)^r * 2) :=
  large_changes T nn ht valid ha hn ((div_nonneg (pow_nonneg q _) hz.le).trans star)
    (by positivity) hj hk hv site edge large
    (fixed_record nn hp u q hz cap star hr.le hj hq.le (pair_tape_bound nn hq.le typ)) r

end Response.Regular
