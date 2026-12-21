module

public import TrueFourCycleEffectiveSignedResourceProxyTetraOrderedRosterTail
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset MeasureTheory Filter
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open JSP960.BookPrivateCavity.SameM JSP960.BookSingleSurvival.SpreadFromGuard
open JSP960.RemovalProcess JSP960.RemovalTerminalLaw JSP960.TerminalInvariants
open scoped BigOperators Classical Topology
noncomputable section

theorem effective_proxy_guarded_host_mean_add
    (T : Finset Offer) (good : ℕ→Graph→Prop) (f g : Graph→ℝ) (n i : ℕ) (G : Graph) :
    guardedHostMean T good (fun H=>f H+g H) n i G=
      guardedHostMean T good f n i G+guardedHostMean T good g n i G := by
  induction n generalizing i G with
  | zero => by_cases H : good i G <;> simp [guardedHostMean,H]
  | succ n ih =>
    by_cases H : good i G
    · simp [guardedHostMean,H,ih,sum_add_distrib,add_div]
    · simp [guardedHostMean,H]

/-- Take the short-length catalogue finite *before* the n limit.
This provides a single good true prefix event for all continuation horizons and all
path sectors using the same finitely many occupied wheel lengths.
The probability budget is 2·#lengths/A; no log-scale lengths enter. -/
theorem effective_proxy_short_wheel_union_eventually
    (s : Finset ℕ) {a : ℝ} (ha : 0<a) :
    ∀ᶠ N : ℕ in atTop, ∀ A : ℝ,0<A →
      guardedHostMean (physicalCompleteOffers N) (t4ActualGood N a)
        (fun g=>if ∃ r∈s,A*(N:ℝ)*(lowerCommonD N)^(r+3)≤
            effectiveCountOccupiedWheels N r g then (1:ℝ) else 0)
        (lowerCommonSteps N) 0 (physicalCompleteGraph N)≤2*(s.card:ℝ)/A := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine Filter.Eventually.of_forall (fun N _ _=>?_)
    have hZero := guardedHostMean_finite_sum (physicalCompleteOffers N) (t4ActualGood N a)
      (∅ : Finset ℕ) (fun _ _=>0) (lowerCommonSteps N) 0 (physicalCompleteGraph N)
    simp at hZero
    simp [hZero]
  | @insert r s hr ih =>
    filter_upwards [effective_occupied_wheel_prefix_tail_eventually r ha,ih] with N hR hS
    intro A hA
    let R := fun G : Graph=>if A*(N:ℝ)*(lowerCommonD N)^(r+3)≤
      effectiveCountOccupiedWheels N r G then (1:ℝ) else 0
    let S := fun G : Graph=>if ∃ k∈s,A*(N:ℝ)*(lowerCommonD N)^(k+3)≤
      effectiveCountOccupiedWheels N k G then (1:ℝ) else 0
    refine (guardedHostMean_mono _ _ _ (fun G=>R G+S G) (fun G=>?_) _ _ _).trans ?_
    · unfold R S
      simp only [Finset.exists_mem_insert]
      by_cases hR : A*(N:ℝ)*(lowerCommonD N)^(r+3)≤effectiveCountOccupiedWheels N r G <;>
        by_cases hS : ∃ k∈s,A*(N:ℝ)*(lowerCommonD N)^(k+3)≤effectiveCountOccupiedWheels N k G <;>
        norm_num [hR,hS]
    · rw [effective_proxy_guarded_host_mean_add]
      refine (add_le_add (hR A hA) (hS A hA)).trans_eq ?_
      rw [Finset.card_insert_of_not_mem hr,Nat.cast_add,Nat.cast_one]
      ring

#print axioms effective_proxy_short_wheel_union_eventually
end
end JSP960.TrueFourCycle
