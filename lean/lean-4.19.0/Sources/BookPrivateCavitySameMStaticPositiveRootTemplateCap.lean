module

public import BookPrivateCavitySameMStaticPositiveRootTemplateRoster
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM
open Finset Filter JSP960.CodegreeMomentAssembly
open JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.JointRankLaw
open scoped BigOperators Topology Classical
noncomputable section
set_option maxHeartbeats 400000

def t4RootedBoundedSizeBad (K : ℕ) (σ : ℝ) (n : ℕ) (G : Graph) : Prop :=
  ∃ i : Fin (K+1),∃ z : t4RootedFiniteChart (Fin i.val),t4RootedChartBad σ n G z

attribute [local irreducible] actualRankLaw physicalCompleteOffers physicalCompleteGraph
  t4ActualPrefixHost t4RootedChartBad

theorem t4_rooted_all_bounded_templates {a : ℝ} (ha : 0<a) (ha' : a<canonicalBFLGamma)
    (K : ℕ) (q σ : ℝ) (hq : 0≤q) (hσ : 0<σ) :
    ∀ᶠ n : ℕ in atTop,
      prob (actualRankLaw (physicalCompleteOffers n)) (fun r=>t4ClassicalBit
        (t4RootedBoundedSizeBad K σ n (t4ActualPrefixHost n r)))≤(n:ℝ)^(-q) := by
  let U (n : ℕ) (i : Fin (K+1)) (r : ActualRank (physicalCompleteOffers n)) :=
    ∃ z : t4RootedFiniteChart (Fin i.val),t4RootedChartBad σ n (t4ActualPrefixHost n r) z
  have hAll : ∀ᶠ n : ℕ in atTop,∀ i : Fin (K+1),
      prob (actualRankLaw (physicalCompleteOffers n)) (fun r=>t4ClassicalBit (U n i r))≤
      (n:ℝ)^(-(q+1)) := by
    rw [Filter.eventually_all]
    intro i
    exact t4_rooted_chart_true_cut (Fin.val : Fin i.val→ℕ)
      (fun _ _ h=>h) ha ha' (q+1) σ (by linarith) hσ
  filter_upwards [hAll,eventually_ge_atTop (K+1)] with n hn hN
  have hn0 : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hC : Fintype.card (Fin (K+1))≤n := by simpa only [Fintype.card_fin] using hN
  exact t4_prob_classical_chart_sum hn0 hC (actualRankLaw (physicalCompleteOffers n)) (U n) q hn

theorem t4_no_bad_template_get_bound {K k n : ℕ} {σ : ℝ} {G : Graph}
    (h : ¬t4RootedBoundedSizeBad K σ n G) (hk : k≤K)
    (R : Finset (Fin k)) (E : Finset (Fin k×Fin k)) (hE : ∀ e∈E,e.1<e.2)
    (ρ : Fin k→Fin n) :
    t4RootedTemplateCount R ρ E G <
      (n:ℝ)^σ*(((n:ℝ)^(univ \ R).card*(t4CutP n)^E.card)/t4RootedMin n (t4CutP n) R E) := by
  apply lt_of_not_ge
  intro hBig
  unfold t4RootedBoundedSizeBad at h
  apply h
  refine ⟨⟨k,by omega⟩,⟨(R,E),hE⟩,?_⟩
  unfold t4RootedChartBad
  exact ⟨ρ,hBig⟩

end
end JSP960.BookPrivateCavity.SameM
