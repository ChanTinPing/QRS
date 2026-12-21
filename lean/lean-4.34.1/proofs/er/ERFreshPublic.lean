module

public import ERPublicPrice
public import ERFreshTotal
@[expose] public section

/-! Average the enlarged comparison over the actual fresh public
degree. The column index in each record remains public. -/
noncomputable section
namespace Response.ERLower.SingleStage
open Equiv Finset Response.ER Response.ER.Profile Response.ER.Probe Response.SATGraph Pairing
open scoped Classical

variable {A Z Y S : Type} [Fintype A] [Fintype Z] [Fintype S]
    {rev : A → A} {m h H : ℕ} (B : SingleStage rev Z Y S m h H)

variable [Fintype Y] [Nonempty S] [Nonempty A] {U L D : Type} [Fintype U]
    [Fintype D] [Fintype L] (star : U → Fin h → A) (layout : L × Bool ≃ Fin h)
    (q : Probe.Law D) (u : D → Probe.Law U)

def publicAdd [dec : DecidableEq S] (t : ℕ) : Probe.Law (D × AddLog Y S A h t) := by
  have eq : dec = Classical.typeDecidableEq S := Subsingleton.elim _ _
  subst dec
  exact B.announcedAdd star layout q u t

theorem public_entropy [dec : DecidableEq S] (t : ℕ) :
    entropy (B.publicAdd star layout q u t) = B.addEntropy star layout q u t := by
  have eq : dec = Classical.typeDecidableEq S := Subsingleton.elim _ _
  subst dec
  rfl

theorem public_total [dec : DecidableEq S] {r₀ c C : ℝ} (pos : 0 ≤ r₀)
    (fit : B.Enough r₀) (hc : 0 ≤ c) (t : ℕ) (F : D × AddLog Y S A h t → ℝ)
    (short : ∀ j y o, ShortGraph c (fun g => F (j,y,o,g)))
    (osc : ∀ x y, F x ≤ F y + C) :
    avg (B.publicAdd star layout q u t) F ≤
      avg q (fun j => avg (prefixLaw B.q B.requests m)
        (B.freshTest (u j) star t (fun x => F (j,x)))) +
      bad (prefixLaw B.q B.requests m) B.event * C + h*r₀*(h*(8*c)) := by
  have eq : dec = Classical.typeDecidableEq S := Subsingleton.elim _ _
  subst dec
  change avg (B.announcedAdd star layout q u t) F ≤ _
  rw [announcedAdd,avg_joint]
  have cmp := Probe.mono q (fun j => B.fresh_total (u j) star layout pos fit hc t
    (fun x => F (j,x)) (short j) (fun _ _ => osc _ _))
  rwa [Probe.add,Probe.add,avg_const,avg_const] at cmp

#print axioms public_total
end Response.ERLower.SingleStage
