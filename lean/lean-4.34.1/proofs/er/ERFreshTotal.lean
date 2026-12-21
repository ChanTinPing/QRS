module

public import ERFreshGuard
@[expose] public section

/-! No observation of the latent success flag is needed. -/
noncomputable section
namespace Response.ERLower
open Equiv Finset Response.ER Response.ER.Profile Response.ER.Probe Response.SATGraph Pairing
open scoped Classical

variable {A S I J : Type} [Fintype A] [Fintype S] [Fintype I] [Fintype J]
    {rev : A → A} {w : S → A} {r : I → A} {v : J → A} (hr : Function.Involutive rev)

variable [DecidableEq S]

def orderDraw (w : S → A) (r : I → A) : Probe.Law (Graph S) :=
  if _h : Nonempty (BlankOrder rev w r) then
    push (uniform (BlankOrder rev w r)) (fun d => (sewBlank hr d).adj)
  else push (uniform Unit) (fun _ => (Pairing.blank rev w).adj)

omit [Fintype A] in
theorem order_mean (w : S → A) (r : I → A) (f : Graph S → ℝ) :
    orderRead hr w r f = avg (orderDraw hr w r) f := by
  unfold orderRead orderDraw
  split <;> simp only [avg_push,avg_const]

end Response.ERLower

namespace Response.ERLower.SingleStage
open Equiv Finset Response.ER Response.ER.Profile Response.ER.Probe Response.SATGraph Pairing
open scoped Classical

variable {A Z Y S : Type} [Fintype A] [Fintype Z] [Fintype S]
    {rev : A → A} {m h H : ℕ} (B : SingleStage rev Z Y S m h H)

variable [Fintype Y] [Nonempty S] [Nonempty A] {U L : Type} [Fintype U] [Fintype L]
    (u : Probe.Law U) (star : U → Fin h → A) (layout : L × Bool ≃ Fin h)

theorem fresh_total {r₀ c C : ℝ} (pos : 0 ≤ r₀) (fit : B.Enough r₀) (hc : 0 ≤ c)
    (t : ℕ) (F : AddLog Y S A h t → ℝ)
    (short : ∀ y o, ShortGraph c (fun g => F (y,o,g)))
    (osc : ∀ x y, F x ≤ F y + C) :
    avg (B.rowAdd u star layout t) F ≤
      avg (prefixLaw B.q B.requests m) (B.freshTest u star t F) +
        bad (prefixLaw B.q B.requests m) B.event * C + h*r₀*(h*(8*c)) := by
  refine (B.fresh_average u star layout pos fit hc t F short).trans (add_le_add ?_ le_rfl)
  refine release_guard _ _ B.positive _ (fun x y => ?_)
  unfold freshTest
  refine range_avg _ _ _ _ (fun a b => ?_)
  refine range_avg _ _ _ _ (fun v w => ?_)
  rw [order_mean,order_mean]
  exact range_avg _ _ _ _ (fun _ _ => osc _ _)

#print axioms fresh_total
end Response.ERLower.SingleStage
