module

public import TrueFourCycleEffectiveMixedActualPrefixTail
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset Filter JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.GlobalRankLaw JSP960.CodegreeMomentAssembly
open JSP960.BookSingleSurvival.PrefixExpectation JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookPrivateCavity.SameM JSP960.BookPrivateCavity.SameM.DegreeEnergy
open scoped Classical Topology BigOperators
noncomputable section

theorem effective_t4_actual_guard_loss {a : ℝ} (ha : 0<a) (hΓ : a<canonicalBFLGamma)
    (q : ℝ) (hq : 0≤q) :
    ∀ᶠ N : ℕ in atTop,
      let T := physicalCompleteOffers N
      let H := lowerCommonSteps N
      let G := physicalCompleteGraph N
      prob (actualRankLaw T) (fun u=> !(actualRankGate T H G (t4ActualGood N a) u)) ≤ 5*(N:ℝ)^(-q) := by
  filter_upwards [t4_actual_good_pass ha hΓ q hq] with N hGood
  intro T H G
  let g := actualRankGate T H G (t4ActualGood N a)
  have hProb : prob (actualRankLaw T) g=guardedSeedSurvival T ∅ (t4ActualGood N a) H 0 G := by
    have h := t4_prefix_guarded_event_exact N (t4ActualGood N a) (fun _=>True)
    simp only [and_true,ite_true] at h
    have h' : prob (actualRankLaw T) g = guardedHostMean T (t4ActualGood N a) (fun _=>1) H 0 G := h
    rw [h',←guardedHostMean_seed T (t4ActualGood N a) ∅ H 0 G]
    have hI : (fun _ : Graph => (1:ℝ)) = hostSeedIndicator (∅ : Finset Edge) := by
      funext x
      simp [hostSeedIndicator]
    rw [hI]
  have hSum : prob (actualRankLaw T) g+prob (actualRankLaw T) (fun u=> !(g u))=1 := by
    unfold prob
    rw [←Finset.sum_add_distrib,←(actualRankLaw T).total]
    apply Finset.sum_congr rfl
    intro x _
    cases hx : g x <;> simp [hx,bit]
  change prob (actualRankLaw T) (fun u=> !(g u))≤_
  rw [hProb] at hSum
  linarith only [hSum,hGood]

theorem effective_strong_actual_guard_loss {a c : ℝ} (ha : 0<a) (hΓ : a<canonicalBFLGamma)
    (hc : 0<c) (hca : 6*c≤a) (hcw : 6*c≤2*sharedCutEta) (hcm : 6*c≤1/2)
    (q : ℝ) (hq : 0≤q) :
    ∃ r : ℕ,∀ᶠ N : ℕ in atTop,
      let T := physicalCompleteOffers N
      let H := lowerCommonSteps N
      let G := physicalCompleteGraph N
      prob (actualRankLaw T) (fun u=> !(actualRankGate T H G (degreeGateStrongPrefix N r a) u))≤
        7*(N:ℝ)^(-q) := by
  obtain ⟨r,hAdd⟩ := degree_gate_strong_prefix_base_loss hc hca hcw hcm q hq
  refine ⟨r,?_⟩
  filter_upwards [effective_t4_actual_guard_loss ha hΓ q hq,hAdd] with N hOld hAddN
  intro T H G
  let V := actualRankGate T H G (t4ActualGood N a)
  let W := actualRankGate T H G (degreeGateStrongPrefix N r a)
  have h := (add_le_add hOld hAddN)
  refine le_trans ?_ (h.trans_eq (by ring))
  change prob (actualRankLaw T) (fun u=> !(W u)) ≤
    prob (actualRankLaw T) (fun u=> !(V u))+
      prob (actualRankLaw T) (fun u=>V u && !(W u))
  unfold prob
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x hx
  rw [←mul_add]
  apply mul_le_mul_of_nonneg_left _ ((actualRankLaw T).weight_nonneg x hx)
  cases hV : V x <;> cases hW : W x <;> simp [hV,hW,bit]

#print axioms effective_strong_actual_guard_loss
end
end JSP960.TrueFourCycle

