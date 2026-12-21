module

public import FVDLRField
@[expose] public section

/-!
# Finite-region specification

A pattern u has one bit per site of Λ. The internal term counts each
pair once in increasing order. For the conditional probability identity
we allow every integrable measurable test depending only on the exterior.
-/

namespace FVGibbs
open MeasureTheory Filter Real
open InfiniteExterior (Ω)
open scoped Topology
noncomputable section

variable (β σ : ℝ) (ω : Ω) (Λ : Finset ℤ)

def pairTerm (u : Pattern Λ) (i j : Λ) :=
  if i < j then coeff β σ ω i j * valSpin u i * valSpin u j else 0

def score (s : Config) (u : Pattern Λ) :=
  (∑ i : Λ, ∑ j : Λ, pairTerm β σ ω Λ u i j) +
    ∑ i : Λ, valSpin u i * exterior β σ ω Λ i s

def gamma (s : Config) (u : Pattern Λ) :=
  exp (score β σ ω Λ s u) / ∑ v : Pattern Λ, exp (score β σ ω Λ s v)

def DLR (p : State) : Prop :=
  ∀ (u : Pattern Λ) (g : Config → ℝ), Outside Λ g → Measurable g →
    Integrable g (p : Measure Config) →
      (∫ s, if restrictSpin Λ s = u then g s else 0 ∂(p : Measure Config)) =
        ∫ s, g s * gamma β σ ω Λ s u ∂(p : Measure Config)

structure Gibbs (p : State) : Prop where
  fields : Fields β σ ω p
  balance : ∀ i, Balance β σ ω p i
  dlr : ∀ T, DLR β σ ω T p

theorem gamma_pos (s : Config) (u : Pattern Λ) : 0 < gamma β σ ω Λ s u :=
  div_pos (exp_pos _) (Finset.sum_pos (fun _ _ => exp_pos _) Finset.univ_nonempty)

theorem gamma_total (s : Config) : ∑ u, gamma β σ ω Λ s u = 1 := by
  unfold gamma
  rw [← Finset.sum_div]
  exact div_self (Finset.sum_pos (fun _ _ => exp_pos _) Finset.univ_nonempty).ne'

theorem gamma_le (s : Config) (u : Pattern Λ) : gamma β σ ω Λ s u ≤ 1 :=
  (Finset.single_le_sum (fun v _ => (gamma_pos β σ ω Λ s v).le)
    (Finset.mem_univ u)).trans_eq (gamma_total β σ ω Λ s)

theorem gamma_meas (u : Pattern Λ) : Measurable (fun s => gamma β σ ω Λ s u) := by
  have he (v : Pattern Λ) : Measurable (fun s => score β σ ω Λ s v) :=
    measurable_const.add (Finset.measurable_fun_sum _ fun i _ =>
      measurable_const.mul (exterior_measurable β σ ω Λ i))
  exact (he u).exp.div (Finset.measurable_fun_sum _ fun v _ => (he v).exp)

theorem gamma_outside (u : Pattern Λ) : Outside Λ (fun s => gamma β σ ω Λ s u) := by
  intro s t h
  have he (i : ℤ) := exterior_outside β σ ω Λ i s t h
  simp only [gamma, score, he]

theorem restrict_meas : Measurable (restrictSpin Λ) :=
  Measurable.of_eval fun i => measurable_pi_apply i.val

theorem restrict_event (u : Pattern Λ) : MeasurableSet {s | restrictSpin Λ s = u} :=
  (restrict_meas Λ) (measurableSet_singleton u)

end
end FVGibbs
