module

public import TrueFourCycleSameMOrdinaryWindowRank
@[expose] public section

/-! Source only. The variation bound pays the centered innovation.
The signed predictable sum can be supplied on the same accepted path. -/
namespace JSP960.TrueFourCycle
open Finset Real JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookSingleSurvival.JointRankLaw
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.RankPermutation
open JSP960.CodegreeMomentAssembly
open scoped Classical BigOperators
noncomputable section

theorem ordinary_stopped_scalar_add (T : Finset Offer) (active : ℕ→Graph→Prop)
    (f g : ℕ→Graph→Offer→ℝ) {k : ℕ} (i : ℕ) (G : Graph) (x y : ℝ)
    (w : PrefixTrace k) :
    ordinaryStoppedScalar T active (fun j S t=>f j S t+g j S t) i G (x+y) w=
      ordinaryStoppedScalar T active f i G x w+ordinaryStoppedScalar T active g i G y w := by
  induction k generalizing i G x y with
  | zero => rfl
  | succ k ih =>
    obtain ⟨t,w⟩ := w
    by_cases h : active i G ∧ (liveProposals T G).Nonempty
    · cases t with
      | none => simp only [ordinaryStoppedScalar,ite_eq_left h]
      | some t =>
        simp only [ordinaryStoppedScalar,ite_eq_left h]
        rw [show x+y+(f i G t+g i G t)=(x+f i G t)+(y+g i G t) by ring]
        exact ih (i+1) (removeOffer G t) (x+f i G t) (y+g i G t) w
    · simp only [ordinaryStoppedScalar,ite_eq_right h]

theorem ordinary_stopped_scalar_eq_innovation_plus_mean (T : Finset Offer)
    (active : ℕ→Graph→Prop) (f : ℕ→Graph→Offer→ℝ) {k : ℕ} (i : ℕ) (G : Graph)
    (w : PrefixTrace k) :
    ordinaryStoppedScalar T active f i G 0 w=
      ordinaryStoppedScalar T active (fun j S t=>f j S t-ordinaryLiveMean T f j S) i G 0 w+
      ordinaryStoppedScalar T active (fun j S _=>ordinaryLiveMean T f j S) i G 0 w := by
  simpa only [zero_add,sub_add_cancel] using
    ordinary_stopped_scalar_add T active
      (fun j S t=>f j S t-ordinaryLiveMean T f j S)
      (fun j S _=>ordinaryLiveMean T f j S) i G 0 0 w

theorem ordinary_stopped_host_score_eq_accepted_sum (T : Finset Offer)
    (active : ℕ→Graph→Prop) (f : ℕ→Graph→ℝ) (k i : ℕ) (G : Graph)
    (w : PrefixTrace k) (z : ℝ)
    (hw : traceGood (fun j S=>active j S ∧ (liveProposals T S).Nonempty) i G w) :
    ordinaryStoppedScalar T active (fun j S _=>f j S) i G z w =
      z+∑ j∈range k,f (i+j) (ordinaryTraceHostAt j G w) := by
  induction k generalizing i G z with
  | zero => simp [ordinaryStoppedScalar]
  | succ k ih =>
    obtain ⟨t,w⟩ := w
    cases t with
    | none => simp [traceGood] at hw
    | some t =>
      have hh : (active i G ∧ (liveProposals T G).Nonempty) ∧
          traceGood (fun j S=>active j S ∧ (liveProposals T S).Nonempty)
            (i+1) (removeOffer G t) w := by simpa [traceGood,advance] using hw
      simp only [ordinaryStoppedScalar,ite_eq_left hh.1]
      rw [ih (i+1) (removeOffer G t) w (z+f i G) hh.2,Finset.sum_range_succ']
      simp only [Nat.add_zero,ordinaryTraceHostAt,advance]
      have hSum :
          (∑ j∈range k,f (i+1+j) (ordinaryTraceHostAt j (removeOffer G t) w))=
          ∑ j∈range k,f (i+(j+1)) (ordinaryTraceHostAt j (removeOffer G t) w) :=
        Finset.sum_congr rfl (fun j _=>by rw [show i+1+j=i+(j+1) by omega])
      rw [hSum]
      ring

theorem ordinary_actual_stopped_raw_rank_absolute_of_signed_path (T : Finset Offer)
    (active : ℕ→Graph→Prop) (f : ℕ→Graph→Offer→ℝ) (k : ℕ) (G : Graph) (hG : G.Nodup)
    (b : ℕ→ℝ) (hb : ∀ i,0≤b i)
    (hJ : ∀ i G,active i G → ∀ t∈liveProposals T G,(f i G t)^2≤b i)
    {m : ℕ} (e : Fin m ≃ OfferType T.toList) {u v : ℝ} (hu : 0<u) :
    let keep := fun w : PrefixTrace k=>traceGood (fun i S=>active i S ∧ (liveProposals T S).Nonempty) 0 G w
    let D := fun w : PrefixTrace k=>ordinaryStoppedScalar T active
      (fun j S _=>ordinaryLiveMean T f j S) 0 G 0 w
    prob (rankOutcomeLaw e) (fun r=>
      let w := acceptedTrace k (scan G (rankList r)).2
      decide (keep w ∧ u+v < |ordinaryStoppedScalar T active f 0 G 0 w|))≤
    (∑ j∈range k,b j)/u^2+
      prob (rankOutcomeLaw e) (fun r=>
        let w := acceptedTrace k (scan G (rankList r)).2
        decide (keep w ∧ v < |D w|)) := by
  intro keep D
  let Q := prefixLaw T k G
  let M (w : PrefixTrace k) := ordinaryStoppedScalar T active
    (fun j S t=>f j S t-ordinaryLiveMean T f j S) 0 G 0 w
  let B (w : PrefixTrace k) := decide (u < |M w|)
  let C (w : PrefixTrace k) := decide (keep w ∧ v < |D w|)
  let P (w : PrefixTrace k) := decide (keep w ∧ u+v < |ordinaryStoppedScalar T active f 0 G 0 w|)
  have hE : mean Q (fun w=>M w^2)≤∑ j∈range k,b j := by
    have H : mean Q (fun w=>M w^2) =
        degreeGateInnovationEnergy T active (fun l S t (_ : Unit)=>f l S t) k 0 G (fun _=>0) :=
      ordinary_trace_innovation_energy T active f k 0 G 0
    rw [H]
    simpa [degreeGateVectorSq] using degree_gate_innovation_energy_deterministic_budget T active
      (fun l S t (_ : Unit)=>f l S t) b hb
      (fun l S hg t ht=>by simpa [degreeGateVectorSq] using hJ l S hg t ht) k 0 G (fun _=>0)
  have hM : prob Q B≤(∑ j∈range k,b j)/u^2 := by
    have H := ordinary_finite_lower_tail_ledger Q B M (fun _=>0) (fun _=>le_rfl) hu
      (fun w hw=>Or.inl (le_of_lt (of_decide_eq_true hw)))
    have hZero : mean Q (fun _=>0)=0 := by simp [mean]
    rw [hZero,zero_div,add_zero] at H
    exact H.trans (div_le_div_of_nonneg_right hE (sq_nonneg u))
  have hUnion : prob Q P≤prob Q B+prob Q C := by
    apply ordinary_finite_prob_union_of_imp
    intro w hw
    have h : keep w ∧ u+v < |ordinaryStoppedScalar T active f 0 G 0 w| := of_decide_eq_true hw
    by_cases hMu : u < |M w|
    · exact Or.inl (decide_eq_true hMu)
    · apply Or.inr
      apply decide_eq_true
      refine ⟨h.1,?_⟩
      have hEq : ordinaryStoppedScalar T active f 0 G 0 w=M w+D w :=
        ordinary_stopped_scalar_eq_innovation_plus_mean T active f 0 G w
      rw [hEq] at h
      linarith only [h.2,abs_add_le (M w) (D w),le_of_not_gt hMu]
  change prob (rankOutcomeLaw e) (fun r=>P (acceptedTrace k (scan G (rankList r)).2))≤
    (∑ j∈range k,b j)/u^2+prob (rankOutcomeLaw e) (fun r=>C (acceptedTrace k (scan G (rankList r)).2))
  rw [←ordinary_generic_prefix_rank_prob T k G hG P e,←ordinary_generic_prefix_rank_prob T k G hG C e]
  exact hUnion.trans (add_le_add_left hM _)

#print axioms ordinary_actual_stopped_raw_rank_absolute_of_signed_path
end
end JSP960.TrueFourCycle
