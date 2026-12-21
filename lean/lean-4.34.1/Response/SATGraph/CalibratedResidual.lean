module

public import Response.SATGraph.CenterPanel
public import Response.SATGraph.SignedResidual
@[expose] public section

/-!
# The response residual on the entropy-weighted table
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


variable [NeZero n] (next : Fin (n+1) ↪ Γ) (c : Bool) (f : UnitTest A)
    (F : Panel.Sensor A) {T : ℕ} {ρ ε C : ℝ}
    (near : (stage B).Near ρ) (hC : 0 ≤ C)
    (norm : ∀ z : Fin (b+b-1) → Bool × A, normalizer (fun x => M.p.w x.2) z ≤ C)
    (he : 0 ≤ ε)

variable {m' H' : ℕ} [NeZero H'] {d' q η δ : ℝ}
    (U : M.Safe (n+1) m' H' d') (hd : m' = m + (b+b-1))
    (coh : ∀ j, loc j = next j.succ)
    (h₀ : 0 < q) (hp : ∀ a, q ≤ M.p.w a)
    (tariff : HoleTariff M.p ((n+1)*b) m' H' (b+b-1) d' η δ)

variable {θ : ℝ} (v : (stage B).Cover ρ θ)

def errorPrice (A : Type) [Fintype A] (b T : ℕ) (ε θ C price : ℝ) :=
  let R := 1 + Packet.predictCap (b+b-1) C
  3*R*price + 4*ε^3*(T*((2*R*R)*(Fintype.card A*θ)))

include hC norm he hd coh h₀ hp tariff in
theorem center_square :
    4*ε^3 * (stage B).exposure v (M.test loc) (uniform _) T
      (fun Y => (M.residual c f (Panel.center Y))^2) ≤
    errorPrice A b T ε θ C (tax B U Γ T q η δ ε C ρ) := by
  let G := (Panel.stat c f).difference (M.prediction c f hC norm)
  have h := mul_le_mul_of_nonneg_left (center_price B loc v (G.product G) T)
    (by positivity : 0 ≤ 4*ε^3)
  rw [mul_add] at h
  have h₂ := residual_square (T:=T) B loc next c f v.near hC norm he U hd coh h₀ hp tariff
  simp only [sq] at h₂ ⊢
  exact h.trans (add_le_add h₂ le_rfl)


end Slate.Garden
end Response.SATGraph
