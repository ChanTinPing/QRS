module

public import Response.SATGraph.Recenter
public import Response.SATGraph.Packet
@[expose] public section

/-!
# Replacing the uncentred empirical posterior in the score

The table may be indexed by both side and letter. The bound is uniform
even at zero mixed likelihood. No inverse of the mixed likelihood is
taken. Only strictly positive *prior* letter probabilities occur in the
denominators.
-/

open scoped Classical
open Real Finset Response.ER Response.ER.Probe Response.ER.Pins
noncomputable section
namespace Response.SATGraph

variable {A I W J U S : Type} {k : ℕ}

def rowBound (P : I → A → ℝ) := ∀ i a, P i a ∈ Set.Icc (0:ℝ) 1

def monoTest (p : A → ℝ) (P : I → A → ℝ) (z : Fin k → A) (j : Fin k → I) :=
  normalizer p z * ∏ i, P (j i) (z i)

variable {p : A → ℝ} {P Q : I → A → ℝ} {C θ r : ℝ}

theorem monoBound (w : Fin k → A) (hp : ∀ a, p a ∈ Set.Ioc (0:ℝ) 1)
    (hc : normalizer p w ≤ C) (hP : rowBound P) (j : Fin k → I) :
    monoTest p P w j ∈ Set.Icc (0:ℝ) C := by
  have hp' := (normalizer_pos w p hp).le
  constructor
  · exact mul_nonneg hp' (prod_nonneg (fun i _ => (hP _ _).1))
  refine (mul_le_of_le_one_right hp' ?_).trans hc
  have one (S : Finset (Fin k)) : ∏ i ∈ S, P (j i) (w i) ≤ 1 := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert i s h ih =>
      rw [prod_insert h]
      exact (mul_le_of_le_one_right (hP _ _).1 ih).trans (hP _ _).2
  exact one univ

theorem monoDist (w : Fin k → A) (hp : ∀ a, p a ∈ Set.Ioc (0:ℝ) 1)
    (hc : normalizer p w ≤ C) (hP : rowBound P) (hQ : rowBound Q)
    (dist : ∀ i a, |P i a - Q i a| ≤ θ) (j : Fin k → I) :
    |monoTest p P w j - monoTest p Q w j| ≤ C*(k*θ) := by
  have hp' := (normalizer_pos w p hp).le
  rw [monoTest,monoTest,← mul_sub,abs_mul,abs_of_nonneg hp']
  apply mul_le_mul hc _ (abs_nonneg _) (hp'.trans hc)
  apply (prod_variation (fun i => hP (j i) (w i)) (fun i => hQ (j i) (w i))).trans
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
    sum_le_sum (s:=univ) (fun i _ => dist (j i) (w i))

namespace Packet
variable [Fintype U] (B : Packet A U k)

def density (p : A → ℝ) (P : I → A → ℝ) (j : Fin k → I) :=
  avg B.law (fun u => monoTest p P (B.request u) j)

def readCost [Fintype I] [Nonempty I] (p : A → ℝ) (P : I → A → ℝ) :=
  avg (uniform (Fin k → I)) fun j => cash (B.density p P j)

theorem cost_change [Fintype I] [Nonempty I]
    (hp : ∀ a, p a ∈ Set.Ioc (0:ℝ) 1) (hc : ∀ w : Fin k → A, normalizer p w ≤ C)
    (hP : rowBound P) (hQ : rowBound Q)
    (dist : ∀ i a, |P i a - Q i a| ≤ θ) (hr : 0 < r) :
    |B.readCost p P - B.readCost p Q| ≤ price C r * (C * (k * θ)) + r := by
  apply (abs_avg_sub _ _ _).trans
  refine (Probe.mono _ (g:=fun _ => price C r * (C * (k * θ)) + r) ?_).trans_eq (avg_const _ _)
  intro j
  have hb (V : I → A → ℝ) (hv : rowBound V) : B.density p V j ∈ Set.Icc (0:ℝ) C :=
    avg_closed B.law (fun u => monoBound _ hp (hc _) hv j)
  apply (cash_change (hb _ hP) (hb _ hQ) hr).trans
  apply add_le_add _ le_rfl
  apply mul_le_mul_of_nonneg_left _ (price_nonneg C r)
  apply (abs_avg_sub _ _ _).trans
  exact (Probe.mono B.law (g:=fun _ => C*(k*θ)) (fun u =>
    monoDist (B.request u) hp (hc _) hP hQ dist j)).trans_eq (avg_const _ _)

end Packet

end Response.SATGraph
