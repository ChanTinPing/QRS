module

public import TrueFourCycleSameMOrdinaryStoppedScalar
@[expose] public section

/-! Source-only: a finite one-sided stopped-rank theorem. Only the
negative predictable drift is paid; no absolute total drift hypothesis. -/
namespace JSP960.TrueFourCycle
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookSingleSurvival.JointRankLaw
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.RankPermutation
open JSP960.CodegreeMomentAssembly
open scoped Classical BigOperators
noncomputable section

theorem ordinary_stopped_trace_nonnegative (T : Finset Offer) (active : ℕ → Graph → Prop)
    (f : ℕ → Graph → Offer → ℝ) (hf : ∀ i G u, 0 ≤ f i G u)
    (k i : ℕ) (G : Graph) (z : ℝ) (hz : 0 ≤ z) (w : PrefixTrace k) :
    0 ≤ ordinaryStoppedScalar T active f i G z w := by
  induction k generalizing i G z with
  | zero => exact hz
  | succ k ih =>
    obtain ⟨u,w⟩ := w
    by_cases hA : active i G ∧ (liveProposals T G).Nonempty
    · cases u with
      | none => simpa only [ordinaryStoppedScalar,ite_eq_left hA] using hz
      | some u =>
        simpa only [ordinaryStoppedScalar,ite_eq_left hA] using
          ih (i+1) (removeOffer G u) (z+f i G u) (add_nonneg hz (hf i G u)) w
    · simpa only [ordinaryStoppedScalar,ite_eq_right hA] using hz

theorem ordinary_finite_lower_tail_ledger {X : Type*} (Q : OutcomeLaw X)
    (P : X → Bool) (M C : X → ℝ) (hC : ∀ x,0≤C x) {a : ℝ} (ha : 0<a)
    (hSplit : ∀ x,P x=true → a≤|M x| ∨ a≤C x) :
    prob Q P ≤ mean Q (fun x=>(M x)^2)/a^2 + mean Q C/a := by
  unfold prob mean
  rw [Finset.sum_div,Finset.sum_div,←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x hx
  calc
    _ = Q.weight x * bit (P x) := rfl
    _ ≤ Q.weight x * ((M x)^2/a^2+C x/a) := by
      apply mul_le_mul_of_nonneg_left _ (Q.weight_nonneg x hx)
      cases hb : P x with
      | false =>
        change (0:ℝ)≤(M x)^2/a^2+C x/a
        exact add_nonneg (div_nonneg (sq_nonneg (M x)) (sq_nonneg a))
          (div_nonneg (hC x) ha.le)
      | true =>
        simp only [bit,ite_true]
        rcases hSplit x hb with h | h
        · have hB : (1:ℝ)≤(M x)^2/a^2 := by
            apply (le_div_iff₀ (sq_pos_of_pos ha)).mpr
            rw [one_mul,←sq_abs (M x)]
            exact pow_le_pow_left₀ ha.le h 2
          exact hB.trans (le_add_of_nonneg_right (div_nonneg (hC x) ha.le))
        · have hB : (1:ℝ)≤C x/a := by
            apply (le_div_iff₀ ha).mpr
            simpa only [one_mul] using h
          exact hB.trans (le_add_of_nonneg_left (div_nonneg (sq_nonneg (M x)) (sq_nonneg a)))
    _ = Q.weight x*(M x)^2/a^2+Q.weight x*C x/a := by
      rw [mul_add,mul_div_assoc,mul_div_assoc]

theorem ordinary_actual_stopped_rank_lower_tail (T : Finset Offer) (active : ℕ → Graph → Prop)
    (J c : ℕ → Graph → ℝ) (k : ℕ) (G : Graph) (hG : G.Nodup) (h0 : 0≤J 0 G)
    (hc : ∀ i G,0≤c i G) (b : ℕ→ℝ) (hb : ∀ i,0≤b i)
    (hD : ∀ i G,active i G → (liveProposals T G).Nonempty →
      -c i G ≤ ordinaryLiveMean T (fun l S u=> J (l+1) (removeOffer S u)-J l S) i G)
    (hJ : ∀ i G,active i G → ∀ u∈liveProposals T G,
      (J (i+1) (removeOffer G u)-J i G)^2≤b i)
    {m : ℕ} (e : Fin m ≃ OfferType T.toList) {a : ℝ} (ha : 0<a) :
    prob (rankOutcomeLaw e) (fun r =>
      let w := acceptedTrace k (scan G (rankList r)).2
      decide (traceGood (fun i S=>active i S ∧ (liveProposals T S).Nonempty) 0 G w ∧
        J k (host G w)< -2*a)) ≤
      (∑ j∈Finset.range k,b j)/a^2 +
      (∑ j∈Finset.range k,guardedHostMean T
        (fun i S=>active i S ∧ (liveProposals T S).Nonempty) (c j) j 0 G)/a := by
  let f (i : ℕ) (S : Graph) (u : Offer) := J (i+1) (removeOffer S u)-J i S
  let Q := prefixLaw T k G
  let keep (w : PrefixTrace k) :=
    traceGood (fun i S=>active i S ∧ (liveProposals T S).Nonempty) 0 G w
  let P (w : PrefixTrace k) := decide (keep w ∧ J k (host G w)< -2*a)
  let M (w : PrefixTrace k) :=
    ordinaryStoppedScalar T active (fun l S u=>f l S u-ordinaryLiveMean T f l S) 0 G 0 w
  let C (w : PrefixTrace k) := ordinaryStoppedScalar T active (fun l S _=>c l S) 0 G 0 w
  have hC (w : PrefixTrace k) : 0≤C w :=
    ordinary_stopped_trace_nonnegative T active _ (fun l S _=>hc l S) k 0 G 0 le_rfl w
  have hSplit (w : PrefixTrace k) (hp : P w=true) : a≤|M w| ∨ a≤C w := by
    have hkeep : keep w ∧ J k (host G w)< -2*a := of_decide_eq_true hp
    have hL : J 0 G+M w-C w≤J k (host G w) := by
      simpa only [f,M,C,Nat.zero_add,add_zero,sub_zero] using
        ordinary_trace_scalar_drift_lower T active J c hD k 0 G w 0 0 hkeep.1
    by_cases hm' : a≤|M w|
    · exact Or.inl hm'
    · exact Or.inr (by linarith only [hL,h0,hkeep.2,lt_of_not_ge hm',neg_abs_le (M w)])
  have hE : mean Q (fun w=>M w ^ 2)≤∑ j∈Finset.range k,b j := by
    have hEq : mean Q (fun w=>M w ^ 2) =
        degreeGateInnovationEnergy T active (fun l S u (_ : Unit)=>f l S u) k 0 G (fun _=>0) :=
      ordinary_trace_innovation_energy T active f k 0 G 0
    have hB := degree_gate_innovation_energy_deterministic_budget T active
      (fun l S u (_ : Unit)=>f l S u) b hb
      (fun l S hg u hu=>by simpa [degreeGateVectorSq,f] using hJ l S hg u hu) k 0 G (fun _=>0)
    rw [hEq]
    simpa [degreeGateVectorSq] using hB
  have hCost : mean Q C =
      ∑ j∈Finset.range k,guardedHostMean T
        (fun i S=>active i S ∧ (liveProposals T S).Nonempty) (c j) j 0 G := by
    have hEq : mean Q C = 0+degreeGateBracketTotal T active c k 0 G :=
      ordinary_trace_predictable_cost T active c k 0 G 0
    rw [hEq,zero_add,degree_gate_walk_cost_is_sum_of_prefix_means]
    simp only [Nat.zero_add]
  change prob (rankOutcomeLaw e) (fun r=>P (acceptedTrace k (scan G (rankList r)).2))≤_
  rw [←ordinary_generic_prefix_rank_prob T k G hG P e]
  exact (ordinary_finite_lower_tail_ledger Q P M C hC ha hSplit).trans
    (add_le_add (div_le_div_of_nonneg_right hE (sq_nonneg a)) (by rw [hCost]))

#print axioms ordinary_actual_stopped_rank_lower_tail
end
end JSP960.TrueFourCycle
