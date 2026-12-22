module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostPaidInventory
public import BookPrivateCavitySameMStaticPositiveT4Endpoint
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.IntegerCut
open Filter
open scoped Classical BigOperators Topology
noncomputable section

theorem degree_gate_guarded_mean_mono_terminal (T : Finset Offer) (good : ℕ→Graph→Prop)
    (f g : Graph→ℝ) (n i : ℕ) (G : Graph) (h : ∀ H,good (i+n) H→f H≤g H) :
    guardedHostMean T good f n i G ≤ guardedHostMean T good g n i G := by
  induction n generalizing i G with
  | zero =>
    by_cases hg : good i G
    · simpa [guardedHostMean,hg] using h G (by simpa using hg)
    · simp [guardedHostMean,hg]
  | succ n ih =>
    by_cases hG : good i G
    · simp only [guardedHostMean,ite_eq_left hG]
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply sum_le_sum
      intro u _
      apply ih
      intro H hg
      apply h H
      convert hg using 1
      omega
    · simp [guardedHostMean,hG]

theorem degree_gate_native_host_row_bound (N : ℕ) (a : ℝ) (h L : ℕ) (G : Graph)
    (hG : t4ActualGood N a h G)
    (hL : (1+(N:ℝ)^(-a))*wheelCutDensity N (lowerCommonM₀ N) h≤L) :
    ∀ x y, ((liveProposals (physicalCompleteOffers N) G).filter fun t=>canonicalEdge x y∈t.edges).card≤L := by
  intro x y
  let e := canonicalEdge x y
  by_cases he : e∈G
  · have hRow := hG.1.1.2.2 e (List.mem_toFinset.mpr he)
    have hUpper := (abs_le.mp hRow).2
    have h : ((edgeHitChoices (liveProposals (physicalCompleteOffers N) G) e).card:ℝ) ≤ L := by
      linarith only [hUpper,hL]
    exact_mod_cast h
  · have hEmpty : ((liveProposals (physicalCompleteOffers N) G).filter fun t=>e∈t.edges)=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro t ht
      obtain ⟨ht,hE⟩ := mem_filter.mp ht
      have hLive := (mem_filter.mp ht).2
      exact he (eligible_iff_edges.mp hLive _ hE)
    rw [hEmpty]
    simp

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
