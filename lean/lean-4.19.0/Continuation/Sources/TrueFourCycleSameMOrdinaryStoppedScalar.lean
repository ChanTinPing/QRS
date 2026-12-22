module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostWalkCosts
public import BookSingleSurvivalJointRankLaw
@[expose] public section

/-! Source-only: couple the already checked uniform-live-step innovation
recursor to the literal accepted transcript. This is not a signed drift bound. -/
namespace JSP960.TrueFourCycle
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookSingleSurvival.JointRankLaw
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.RankPermutation
open JSP960.CodegreeMomentAssembly JSP960.BookJointSurvival
open scoped Classical BigOperators
noncomputable section

/-- Same stop convention as the existing vector innovation: keep the
last transition out of a good pre-state; never take a jump out of a bad one. -/
def ordinaryStoppedScalar (T : Finset Offer) (active : ℕ → Graph → Prop)
    (f : ℕ → Graph → Offer → ℝ) :
    {h : ℕ} → ℕ → (G : Graph) → ℝ → PrefixTrace h → ℝ
  | 0, _, _, z, _ => z
  | _+1, i, G, z, w =>
    if active i G ∧ (liveProposals T G).Nonempty then
      match w.1 with
      | none => z
      | some u => ordinaryStoppedScalar T active f (i+1) (removeOffer G u)
          (z+f i G u) w.2
    else z

def ordinaryLiveMean (T : Finset Offer) (f : ℕ → Graph → Offer → ℝ)
    (i : ℕ) (G : Graph) : ℝ :=
  (∑ u ∈ liveProposals T G, f i G u)/((liveProposals T G).card : ℝ)

theorem ordinary_prefix_mean_const (T : Finset Offer) (h : ℕ) (G : Graph) (z : ℝ) :
    mean (prefixLaw T h G) (fun _ => z) = z := by
  unfold mean
  rw [←Finset.sum_mul, (prefixLaw T h G).total,one_mul]

theorem ordinary_trace_innovation_energy (T : Finset Offer) (active : ℕ → Graph → Prop)
    (f : ℕ → Graph → Offer → ℝ) (k i : ℕ) (G : Graph) (z : ℝ) :
    mean (prefixLaw T k G) (fun w =>
      (ordinaryStoppedScalar T active (fun l S u => f l S u-ordinaryLiveMean T f l S)
        i G z w)^2) =
      degreeGateInnovationEnergy T active (fun l S u (_ : Unit) => f l S u)
        k i G (fun _ => z) := by
  induction k generalizing i G z with
  | zero =>
    change mean (prefixLaw T 0 G) (fun _ => z^2) = ∑ _ : Unit, z^2
    rw [ordinary_prefix_mean_const]
    simp
  | succ k ih =>
    by_cases hA : active i G ∧ (liveProposals T G).Nonempty
    · let F (u : Option Offer) (w : PrefixTrace k) :=
        (ordinaryStoppedScalar T active (fun l S b => f l S b-ordinaryLiveMean T f l S)
          (h:=k+1) i G z (⟨u,w⟩ : PrefixTrace (k+1)))^2
      change mean (compoundLaw (liveChoice T G) (fun u => prefixLaw T k (advance G u)))
        (fun x => F x.1 x.2) = _
      rw [compound_mean _ _ F, liveChoice_mean, ite_eq_left hA.2]
      simp only [degreeGateInnovationEnergy,ite_eq_left hA]
      apply congrArg (fun s : ℝ => s / ((liveProposals T G).card : ℝ))
      apply Finset.sum_congr rfl
      intro u _
      simp only [F,ordinaryStoppedScalar,ite_eq_left hA,advance]
      have H := ih (i+1) (removeOffer G u) (z+(f i G u-ordinaryLiveMean T f i G))
      rw [H]
      apply congrArg (degreeGateInnovationEnergy T active (fun l S u (_ : Unit) => f l S u)
        k (i+1) (removeOffer G u))
      funext a
      change z+(f i G u-ordinaryLiveMean T f i G) =
        z+f i G u-ordinaryLiveMean T f i G
      ring
    · simp only [ordinaryStoppedScalar,degreeGateInnovationEnergy,ite_eq_right hA]
      rw [ordinary_prefix_mean_const]
      simp [degreeGateVectorSq]

theorem ordinary_trace_predictable_cost (T : Finset Offer) (active : ℕ → Graph → Prop)
    (c : ℕ → Graph → ℝ) (k i : ℕ) (G : Graph) (z : ℝ) :
    mean (prefixLaw T k G) (fun w =>
      ordinaryStoppedScalar T active (fun l S _ => c l S) i G z w) =
      z+degreeGateBracketTotal T active c k i G := by
  induction k generalizing i G z with
  | zero =>
    change mean (prefixLaw T 0 G) (fun _ => z) = z+0
    rw [ordinary_prefix_mean_const,add_zero]
  | succ k ih =>
    by_cases hA : active i G ∧ (liveProposals T G).Nonempty
    · let F (u : Option Offer) (w : PrefixTrace k) :=
        ordinaryStoppedScalar T active (fun l S _ => c l S)
          (h:=k+1) i G z (⟨u,w⟩ : PrefixTrace (k+1))
      change mean (compoundLaw (liveChoice T G) (fun u => prefixLaw T k (advance G u)))
        (fun x => F x.1 x.2) = _
      rw [compound_mean _ _ F,liveChoice_mean,ite_eq_left hA.2]
      simp only [F,ordinaryStoppedScalar,ite_eq_left hA,advance,ih,degreeGateBracketTotal]
      have hCard : (0 : ℝ) < (liveProposals T G).card := by
        exact_mod_cast Finset.card_pos.mpr hA.2
      rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,add_div]
      field_simp [hCard.ne']
      ring
    · simp only [ordinaryStoppedScalar,degreeGateBracketTotal,ite_eq_right hA,add_zero]
      exact ordinary_prefix_mean_const T _ G z

theorem ordinary_generic_prefix_rank_prob (T : Finset Offer) (k : ℕ)
    (G : Graph) (hG : G.Nodup) (P : PrefixTrace k → Bool)
    {m : ℕ} (e : Fin m ≃ OfferType T.toList) :
    prob (prefixLaw T k G) P = prob (rankOutcomeLaw e)
      (fun r => P (acceptedTrace k (scan G (rankList r)).2)) := by
  let Q := prefixLaw T k G
  have H := mixed_joint_probability_eq_one_rank T k G hG (fun w _ => P w) e
  change prob (compoundLaw Q (fun w => suffixLaw T (host G w))) (fun x => P x.1) = _ at H
  rw [←H]
  change mean Q (fun w => bit (P w)) =
    mean (compoundLaw Q (fun w => suffixLaw T (host G w))) (fun x => bit (P x.1))
  rw [compound_mean _ _ (fun w _ => bit (P w))]
  apply congrArg (mean Q)
  funext w
  unfold mean
  rw [←Finset.sum_mul,(suffixLaw T (host G w)).total,one_mul]

/-- Retained deterministic score drift; the guard used at each visited
pre-state ensures the very same transcript is valid for the stopped payer. -/
theorem ordinary_trace_scalar_drift_lower (T : Finset Offer) (active : ℕ → Graph → Prop)
    (J c : ℕ → Graph → ℝ)
    (hDrift : ∀ i G, active i G → (liveProposals T G).Nonempty →
      -c i G ≤ ordinaryLiveMean T (fun l S u => J (l+1) (removeOffer S u)-J l S) i G)
    (k i : ℕ) (G : Graph) (w : PrefixTrace k) (z b : ℝ)
    (hw : traceGood (fun l S => active l S ∧ (liveProposals T S).Nonempty) i G w) :
    J i G + (ordinaryStoppedScalar T active
      (fun l S u => J (l+1) (removeOffer S u)-J l S-
        ordinaryLiveMean T (fun j A r => J (j+1) (removeOffer A r)-J j A) l S) i G z w) -
      ordinaryStoppedScalar T active (fun l S _ => c l S) i G b w
      ≤ J (i+k) (host G w) + z-b := by
  induction k generalizing i G z b with
  | zero =>
    simp only [ordinaryStoppedScalar,host,Nat.add_zero]
    linarith
  | succ k ih =>
    obtain ⟨u,w⟩ := w
    cases u with
    | none => simp [traceGood] at hw
    | some u =>
      have hh : (active i G ∧ (liveProposals T G).Nonempty) ∧
          traceGood (fun l S => active l S ∧ (liveProposals T S).Nonempty)
            (i+1) (removeOffer G u) w := by
        simpa [traceGood,advance] using hw
      have hC := hDrift i G hh.1.1 hh.1.2
      let m := ordinaryLiveMean T (fun l S u => J (l+1) (removeOffer S u)-J l S) i G
      change -c i G≤m at hC
      have H := ih (i+1) (removeOffer G u) w (z+(J (i+1) (removeOffer G u)-J i G-m))
        (b+c i G) hh.2
      have hIdx : i+1+k=i+(k+1) := by omega
      rw [hIdx] at H
      simp only [ordinaryStoppedScalar,ite_eq_left hh.1,host,advance]
      dsimp only [m] at hC H
      linarith only [hC,H]

#print axioms ordinary_trace_innovation_energy
#print axioms ordinary_trace_predictable_cost
#print axioms ordinary_generic_prefix_rank_prob
#print axioms ordinary_trace_scalar_drift_lower
end
end JSP960.TrueFourCycle
