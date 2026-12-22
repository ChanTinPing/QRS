module

public import CriticalQueryActualStencilLiftedScores
public import CriticalQueryIsolatedRoleTriple
@[expose] public section

/-! Extend the payoff to independent walk replicas by setting it
to zero on repeated labels. The actual distinct-label payoff is
unchanged; the positive bounds then hold with no exceptional tuples. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def distinctTriplePayoff (G : SimpleGraph V) [DecidableRel G.Adj] (x y z : V) : ℝ :=
  if x≠y ∧ x≠z ∧ y≠z then (tripleCodegree G x y z:ℝ) else 0

theorem distinct_triple_payoff_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] (x y z : V) :
    0≤distinctTriplePayoff G x y z := by
  unfold distinctTriplePayoff
  split <;> positivity

theorem distinct_triple_payoff_swap (G : SimpleGraph V) [DecidableRel G.Adj] (x y z : V) :
    distinctTriplePayoff G x y z=distinctTriplePayoff G y x z := by
  have h : (x≠y ∧ x≠z ∧ y≠z)↔(y≠x ∧ y≠z ∧ x≠z) := by
    simp only [ne_comm (a:=x) (b:=y)]; tauto
  unfold distinctTriplePayoff
  by_cases hx : x≠y ∧ x≠z ∧ y≠z
  · rw [ite_eq_left hx,ite_eq_left (h.mp hx)]
    simp only [tripleCodegree,inter_comm (neighbors G x) (neighbors G y)]
  · rw [ite_eq_right hx,ite_eq_right (fun hy=>hx (h.mpr hy))]

theorem distinct_triple_payoff_rot (G : SimpleGraph V) [DecidableRel G.Adj] (x y z : V) :
    distinctTriplePayoff G x y z=distinctTriplePayoff G y z x := by
  have h : (x≠y ∧ x≠z ∧ y≠z)↔(y≠z ∧ y≠x ∧ z≠x) := by
    simp only [ne_comm (a:=x) (b:=y),ne_comm (a:=x) (b:=z)]; tauto
  unfold distinctTriplePayoff
  by_cases hx : x≠y ∧ x≠z ∧ y≠z
  · rw [ite_eq_left hx,ite_eq_left (h.mp hx)]
    unfold tripleCodegree
    rw [inter_assoc,inter_comm (neighbors G x)]
  · rw [ite_eq_right hx,ite_eq_right (fun hy=>hx (h.mpr hy))]

theorem distinct_triple_payoff_le (G : SimpleGraph V) [DecidableRel G.Adj] (x y z : V)
    (B : ℝ) (hB : 0≤B) (hCode : ∀ a b,a≠b→codegreeOff G a b≤B) :
    distinctTriplePayoff G x y z≤B := by
  unfold distinctTriplePayoff
  split
  · rename_i h
    have hC := hCode x y h.1
    simp only [codegreeOff,ite_eq_right h.1] at hC
    apply le_trans _ hC
    apply Nat.cast_le.mpr
    unfold tripleCodegree
    apply card_le_card
    intro w hw
    have H := (mem_inter.mp hw).1
    simpa only [neighbors,hostHits,mem_inter,mem_filter,mem_univ,true_and,and_comm] using H
  · exact hB

theorem distinct_triple_payoff_sum (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V)
    (D B : ℝ) (hD : 0≤D) (hB : 0≤B) (hDeg : ∀ z,degreeReal G z≤D)
    (hCode : ∀ a b,a≠b→codegreeOff G a b≤B) :
    (∑ z,distinctTriplePayoff G x y z)≤D*B := by
  by_cases h : x=y
  · subst y
    simp [distinctTriplePayoff,mul_nonneg hD hB]
  · apply (sum_le_sum (fun z _=>?_)).trans
      (triple_codegree_sum_over_isolated_role G x y h D B hD hDeg (hCode _ _ h))
    unfold distinctTriplePayoff
    split
    · exact le_rfl
    · exact Nat.cast_nonneg _

theorem distinct_triple_at_weakly_uniform_label (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : FiniteLaw V) (x y : V) (D B ρ : ℝ) (hD : 0≤D) (hB : 0≤B) (hρ : 0≤ρ)
    (hDeg : ∀ z,degreeReal G z≤D) (hCode : ∀ a b,a≠b→codegreeOff G a b≤B)
    (hMass : ∀ z,P.mass z≤ρ) :
    pathMean P (fun z=>distinctTriplePayoff G x y z)≤ρ*(D*B) := by
  unfold pathMean
  apply (sum_le_sum (fun z _=>mul_le_mul_of_nonneg_right (hMass z)
    (distinct_triple_payoff_nonneg G x y z))).trans
  rw [←mul_sum]
  exact mul_le_mul_of_nonneg_left (distinct_triple_payoff_sum G x y D B hD hB hDeg hCode) hρ

#print axioms distinct_triple_payoff_sum
#print axioms distinct_triple_at_weakly_uniform_label
end
end JSP960.CriticalQuery.FixedSample
