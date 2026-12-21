module

public import Response.SATGraph.TwinDial
@[expose] public section

/-!
# Empirical report laws obey the response equation in mean square

Use the measured port as a multiplier on the second evaluation of
the same film. Using any bounded Lipschitz multiplier forces the
limiting empirical laws themselves to be fixed, not merely their
annealed barycentre.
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

def residual (M : Garden A X D b) (c : Bool) (f : UnitTest A) (Y : Panel A) :=
  (Panel.stat c f).val Y - M.forecast c f Y

omit [NeZero n] in
theorem tally_sub (g h : Panel A → ℝ) :
    tally B loc T (fun Y => g Y - h Y) = tally B loc T g - tally B loc T h := by
  simp only [tally,avg_sub,sum_sub_distrib]

include near hC norm he hd coh h₀ hp tariff in
theorem residual_test :
    4*ε^3 * |tally B loc T (fun Y => M.residual c f Y * F.val Y)| ≤
      3 * F.cap * tax B U Γ T q η δ ε C ρ := by
  let G := (Panel.stat c f).product F
  let v := fun Y => M.forecast c f Y * F.val Y
  have h₁ := retain_blank (T:=T) B loc next G near hC norm he U hd coh h₀ hp tariff
  have h₂ := retain (T:=T) B loc next c f F near hC norm he U hd coh h₀ hp tariff
  rw [abs_sub_comm] at h₁
  have heq : (fun Y => M.residual c f Y * F.val Y) = fun Y => G.val Y - v Y := by
    funext Y
    exact sub_mul _ _ _
  rw [heq,tally_sub]
  refine (mul_le_mul_of_nonneg_left (abs_sub_le _ (tally U next T G.val) _) (by positivity)).trans ?_
  rw [mul_add]
  exact (add_le_add h₁ h₂).trans_eq (by simp only [G,Panel.Sensor.product,Panel.stat]; ring)

include near hC norm he hd coh h₀ hp tariff in
theorem residual_square :
    4*ε^3 * tally B loc T (fun Y => (M.residual c f Y)^2) ≤
      3*(1 + Packet.predictCap (b+b-1) C)*tax B U Γ T q η δ ε C ρ := by
  let G := (Panel.stat c f).difference (M.prediction c f hC norm)
  have H := residual_test (T:=T) B loc next c f G near hC norm he U hd coh h₀ hp tariff
  simp only [sq]
  exact (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity : 0 ≤ 4*ε^3)).trans H

end Slate.Garden
end Response.SATGraph
