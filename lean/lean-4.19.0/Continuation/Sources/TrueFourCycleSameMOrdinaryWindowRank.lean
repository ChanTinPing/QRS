module

public import TrueFourCycleSameMOrdinaryWindowTrace
@[expose] public section

/-! Source-only original-rank lower tail with a random physical
midpoint. The starting tail remains a genuine joint-rank event. -/
namespace JSP960.TrueFourCycle
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookSingleSurvival.JointRankLaw
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.RankPermutation
open JSP960.CodegreeMomentAssembly
open scoped Classical BigOperators
noncomputable section

theorem ordinary_actual_stopped_raw_rank_lower_tail (T : Finset Offer) (active : ℕ→Graph→Prop)
    (f : ℕ→Graph→Offer→ℝ) (c : ℕ→Graph→ℝ) (k : ℕ) (G : Graph) (hG : G.Nodup)
    (hc : ∀ i G,0≤c i G) (b : ℕ→ℝ) (hb : ∀ i,0≤b i)
    (hD : ∀ i G,active i G → (liveProposals T G).Nonempty → -c i G≤ordinaryLiveMean T f i G)
    (hJ : ∀ i G,active i G → ∀ t∈liveProposals T G,(f i G t)^2≤b i)
    {m : ℕ} (e : Fin m ≃ OfferType T.toList) {u : ℝ} (hu : 0<u) :
    prob (rankOutcomeLaw e) (fun r=>
      let w := acceptedTrace k (scan G (rankList r)).2
      decide (traceGood (fun i S=>active i S ∧ (liveProposals T S).Nonempty) 0 G w ∧
        ordinaryStoppedScalar T active f 0 G 0 w< -2*u)) ≤
      (∑ j∈range k,b j)/u^2+
      (∑ j∈range k,guardedHostMean T
        (fun i S=>active i S ∧ (liveProposals T S).Nonempty) (c j) j 0 G)/u := by
  let Q := prefixLaw T k G
  let keep (w : PrefixTrace k) :=
    traceGood (fun i S=>active i S ∧ (liveProposals T S).Nonempty) 0 G w
  let P (w : PrefixTrace k) := decide (keep w ∧ ordinaryStoppedScalar T active f 0 G 0 w< -2*u)
  let M (w : PrefixTrace k) :=
    ordinaryStoppedScalar T active (fun l S t=>f l S t-ordinaryLiveMean T f l S) 0 G 0 w
  let C (w : PrefixTrace k) := ordinaryStoppedScalar T active (fun l S _=>c l S) 0 G 0 w
  have hC (w : PrefixTrace k) : 0≤C w :=
    ordinary_stopped_trace_nonnegative T active _ (fun l S _=>hc l S) k 0 G 0 le_rfl w
  have hSplit (w : PrefixTrace k) (hp : P w=true) : u≤|M w| ∨ u≤C w := by
    have hkeep : keep w ∧ ordinaryStoppedScalar T active f 0 G 0 w< -2*u := of_decide_eq_true hp
    have hL : M w-C w≤ordinaryStoppedScalar T active f 0 G 0 w := by
      simpa only [M,C,add_zero,sub_zero] using ordinary_trace_negative_drift_to_raw
        T active f c hD k 0 G w 0 0 0 hkeep.1
    by_cases hm' : u≤|M w|
    · exact Or.inl hm'
    · exact Or.inr (by linarith only [hL,hkeep.2,lt_of_not_ge hm',neg_abs_le (M w)])
  have hE : mean Q (fun w=>M w ^ 2)≤∑ j∈range k,b j := by
    have H : mean Q (fun w=>M w ^ 2) =
        degreeGateInnovationEnergy T active (fun l S t (_ : Unit)=>f l S t) k 0 G (fun _=>0) :=
      ordinary_trace_innovation_energy T active f k 0 G 0
    have HB := degree_gate_innovation_energy_deterministic_budget T active
      (fun l S t (_ : Unit)=>f l S t) b hb
      (fun l S hg t ht=>by simpa [degreeGateVectorSq] using hJ l S hg t ht) k 0 G (fun _=>0)
    rw [H]
    simpa [degreeGateVectorSq] using HB
  have hCost : mean Q C = ∑ j∈range k,guardedHostMean T
      (fun i S=>active i S ∧ (liveProposals T S).Nonempty) (c j) j 0 G := by
    have H : mean Q C = 0+degreeGateBracketTotal T active c k 0 G :=
      ordinary_trace_predictable_cost T active c k 0 G 0
    rw [H,zero_add,degree_gate_walk_cost_is_sum_of_prefix_means]
    simp only [Nat.zero_add]
  change prob (rankOutcomeLaw e) (fun r=>P (acceptedTrace k (scan G (rankList r)).2))≤_
  rw [←ordinary_generic_prefix_rank_prob T k G hG P e]
  exact (ordinary_finite_lower_tail_ledger Q P M C hC hu hSplit).trans
    (add_le_add (div_le_div_of_nonneg_right hE (sq_nonneg u)) (by rw [hCost]))

theorem ordinary_actual_accepted_guard_prefix (active : ℕ→Graph→Prop)
    (k j i : ℕ) (hj : j≤k) (G : Graph) (l : List Offer)
    (hw : traceGood active i G (acceptedTrace k l)) :
    traceGood active i G (acceptedTrace j l) := by
  induction k generalizing j i G l with
  | zero =>
    have he : j=0 := by omega
    subst j
    exact hw
  | succ k ih =>
    cases j with
    | zero => exact hw.1
    | succ j =>
      cases l with
      | nil => simp [traceGood,acceptedTrace] at hw
      | cons t l =>
        have hw' : active i G ∧ traceGood active (i+1) (removeOffer G t) (acceptedTrace k l) := by
          simpa [traceGood,acceptedTrace,advance] using hw
        have H := ih j (i+1) (by omega) (removeOffer G t) l hw'.2
        simpa [traceGood,acceptedTrace,advance] using And.intro hw'.1 H

theorem ordinary_finite_prob_union_of_imp {X : Type*} (Q : OutcomeLaw X) (A B C : X→Bool)
    (h : ∀ x,A x=true → B x=true ∨ C x=true) : prob Q A≤prob Q B+prob Q C := by
  unfold prob
  rw [←sum_add_distrib]
  apply sum_le_sum
  intro x hx
  rw [←mul_add]
  apply mul_le_mul_of_nonneg_left _ (Q.weight_nonneg x hx)
  cases hA : A x with
  | false =>
    cases hB : B x <;> cases hC : C x <;> simp [hA,hB,hC,bit]
  | true =>
    rcases h x hA with hB|hC
    · cases hC : C x <;> simp [hA,hB,hC,bit]
    · cases hB : B x <;> simp [hA,hB,hC,bit]

/-- At a genuine earlier accepted index A, only its initial lower tail
is required. Drift and jump premises are asked strictly for i≥A. -/
theorem ordinary_original_rank_window_tail (T : Finset Offer) (active : ℕ→Graph→Prop)
    (J : Graph→ℝ) (A H : ℕ) (hAH : A≤H) (G : Graph) (hG : G.Nodup)
    (c : ℕ→Graph→ℝ) (hc : ∀ i S,0≤c i S)
    (b : ℕ→ℝ) (hb : ∀ i,0≤b i)
    (hD : ∀ i S,A ≤ i → active i S → (liveProposals T S).Nonempty →
      -c i S≤ordinaryLiveMean T (fun _ W t=>J (removeOffer W t)-J W) i S)
    (hJ : ∀ i S,A ≤ i → active i S → ∀ t∈liveProposals T S,(J (removeOffer S t)-J S)^2≤b i)
    {m : ℕ} (e : Fin m ≃ OfferType T.toList) (start : ℝ) {u : ℝ} (hu : 0<u) :
    let good := fun i S=>active i S ∧ (liveProposals T S).Nonempty
    let f r := (scan G (rankList (os:=T.toList) r)).2
    prob (rankOutcomeLaw e) (fun r=>
      let w := acceptedTrace H (f r)
      decide (traceGood good 0 G w ∧ J (host G w)< -(start+2*u))) ≤
    prob (rankOutcomeLaw e) (fun r=>
      let w := acceptedTrace A (f r)
      decide (traceGood good 0 G w ∧ J (host G w)< -start)) +
      ((∑ i∈range H,if A ≤ i then b i else 0)/u^2+
        (∑ i∈range H,guardedHostMean T good (fun S=>if A ≤ i then c i S else 0) i 0 G)/u) := by
  intro good f
  let B (i : ℕ) := if A ≤ i then b i else 0
  let C (i : ℕ) (S : Graph) := if A ≤ i then c i S else 0
  let delta := ordinaryWindowJump A J
  have hB (i : ℕ) : 0≤B i := by unfold B; split <;> simp [hb]
  have hC (i : ℕ) (S : Graph) : 0≤C i S := by unfold C; split <;> simp [hc]
  have hDrift (i : ℕ) (S : Graph) (hi : active i S) (hS : (liveProposals T S).Nonempty) :
      -C i S≤ordinaryLiveMean T delta i S := by
    by_cases hd : A ≤ i
    · simpa only [C,if_pos hd,ordinaryLiveMean,delta,ordinaryWindowJump] using hD i S hd hi hS
    · simp [C,hd,ordinaryLiveMean,delta,ordinaryWindowJump]
  have hJump (i : ℕ) (S : Graph) (hi : active i S) (t : Offer) (ht : t∈liveProposals T S) :
      (delta i S t)^2≤B i := by
    by_cases hd : A ≤ i
    · simpa only [B,delta,ordinaryWindowJump,if_pos hd] using hJ i S hd hi t ht
    · simp [B,delta,ordinaryWindowJump,hd]
  let Y (r : Fin m ≃ OfferType T.toList) :=
    let w := acceptedTrace H (f r)
    decide (traceGood good 0 G w ∧ J (host G w)< -(start+2*u))
  let Z (r : Fin m ≃ OfferType T.toList) :=
    let w := acceptedTrace A (f r)
    decide (traceGood good 0 G w ∧ J (host G w)< -start)
  let K (r : Fin m ≃ OfferType T.toList) :=
    let w := acceptedTrace H (f r)
    decide (traceGood good 0 G w ∧ ordinaryStoppedScalar T active delta 0 G 0 w< -2*u)
  have hImp (r : Fin m ≃ OfferType T.toList) (hY : Y r=true) : Z r=true ∨ K r=true := by
    have hY' : traceGood good 0 G (acceptedTrace H (f r)) ∧
        J (host G (acceptedTrace H (f r)))< -(start+2*u) := of_decide_eq_true hY
    by_cases hz : J (host G (acceptedTrace A (f r)))< -start
    · exact Or.inl (decide_eq_true ⟨ordinary_actual_accepted_guard_prefix good H A 0 hAH G (f r) hY'.1,hz⟩)
    · apply Or.inr
      apply decide_eq_true
      refine ⟨hY'.1,?_⟩
      have hStep := ordinary_window_trace_telescopes T active A J H 0 G (acceptedTrace H (f r)) 0 hY'.1
      rw [Nat.sub_zero,ordinary_trace_hostAt_accepted H A hAH G (f r),zero_add] at hStep
      change ordinaryStoppedScalar T active delta 0 G 0 (acceptedTrace H (f r))< -2*u
      change ordinaryStoppedScalar T active delta 0 G 0 (acceptedTrace H (f r))=_ at hStep
      linarith only [hStep,hY'.2,le_of_not_gt hz]
  change prob (rankOutcomeLaw e) Y≤prob (rankOutcomeLaw e) Z+_
  exact (ordinary_finite_prob_union_of_imp (rankOutcomeLaw e) Y Z K hImp).trans
    (add_le_add_left (ordinary_actual_stopped_raw_rank_lower_tail T active delta C H G hG hC B hB hDrift hJump e hu) _)

#print axioms ordinary_actual_stopped_raw_rank_lower_tail
#print axioms ordinary_original_rank_window_tail
end
end JSP960.TrueFourCycle
