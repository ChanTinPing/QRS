module

public import BookJointSurvivalInducedSlack
@[expose] public section

/-! Canonical deterministic part of the enhanced graph guard. The
induced-set test can be made on labels below n, even though the
enumerated retained codes use subsets of the ambient natural numbers. -/
namespace JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookPrivateCavity JSP960.CodegreeMomentAssembly Filter
open scoped Topology
noncomputable section
local instance (P : Prop) : Decidable P := Classical.propDecidable P
local instance : DecidableEq Offer := Classical.decEq _

def sharedInducedBad (n : ℕ) : ℕ → Graph → Prop :=
  badInducedSetWithSlack (Finset.range n) (lowerCommonSteps n) (lowerCommonM₀ n) ((Real.log (n:ℝ))^2)

def sharedEnhancedGuard (n : ℕ) (base : ℕ → Graph → Prop) (i : ℕ) (G : Graph) : Prop :=
  base i G ∧ ¬sharedInducedBad n i G

theorem induced_count_within_label_set (U V : Finset ℕ) (G : Graph)
    (hlabels : ∀ e ∈ G.toFinset, e.1 ∈ V ∧ e.2 ∈ V) :
    inducedTrackCount (inducedGuardEdges U) G =
      inducedTrackCount (inducedGuardEdges (U ∩ V)) G := by
  apply congrArg Finset.card
  ext e
  simp only [inducedGuardEdges,Finset.mem_inter,Finset.mem_filter,Finset.mem_product]
  have hh := hlabels e
  tauto

theorem induced_count_zero_of_singleton_or_empty {U : Finset ℕ} (G : Graph) (hU : U.card < 2) :
    inducedTrackCount (inducedGuardEdges U) G = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro e he
  obtain ⟨hm,hlt⟩ := Finset.mem_filter.mp (Finset.mem_inter.mp he).2
  obtain ⟨h1,h2⟩ := Finset.mem_product.mp hm
  have h : ({e.1,e.2} : Finset ℕ) ⊆ U := by
    intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with h | h
    · exact h ▸ h1
    · exact h ▸ h2
  have hh := Finset.card_le_card h
  rw [Finset.card_pair hlt.ne] at hh
  omega

theorem all_induced_bounds_of_no_labeled_failure (V : Finset ℕ) (steps i : ℕ)
    (m₀ τ : ℝ) (G : Graph) (hi : i ≤ steps) (hτ : 0 ≤ τ)
    (hp : 0 ≤ (m₀-3*(i:ℝ))/m₀)
    (hlabels : ∀ e ∈ G.toFinset, e.1 ∈ V ∧ e.2 ∈ V)
    (hgood : ¬badInducedSetWithSlack V steps m₀ τ i G) :
    ∀ U : Finset ℕ, (inducedTrackCount (inducedGuardEdges U) G:ℝ) ≤
      2*((m₀-3*(i:ℝ))/m₀)*(U.card:ℝ)^2+1728*τ*U.card := by
  intro U
  rw [induced_count_within_label_set U V G hlabels]
  let W := U ∩ V
  by_cases hW : 2 ≤ W.card
  · have hz : (inducedTrackCount (inducedGuardEdges W) G:ℝ) <
        2*((m₀-3*(i:ℝ))/m₀)*(W.card:ℝ)^2+1728*(W.card:ℝ)*τ := by
      apply lt_of_not_ge
      intro hf
      exact hgood ⟨hi,W,Finset.inter_subset_right,hW,hf⟩
    have hCard : (W.card:ℝ) ≤ U.card := by
      exact_mod_cast Finset.card_le_card (Finset.inter_subset_left : W ⊆ U)
    have h1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hCard 2)
      (show 0 ≤ 2*((m₀-3*(i:ℝ))/m₀) by positivity)
    have h2 := mul_le_mul_of_nonneg_left hCard (show 0 ≤ 1728*τ by positivity)
    exact hz.le.trans (by linarith)
  · rw [induced_count_zero_of_singleton_or_empty G (by omega : W.card < 2),Nat.cast_zero]
    positivity

structure SharedCutBaseData (n : ℕ) (u δ : ℝ) (T : Finset Offer) (g : Graph)
    (base : ℕ → Graph → Prop) : Prop where
  startNodup : g.Nodup
  fullSize : T.card ≤ n^3
  startLabel : ∀ e ∈ g.toFinset, e.1 < e.2 ∧ e.2 < n
  point : ∀ i G, base i G →
    i ≤ lowerCommonSteps n ∧ G.Nodup ∧ (G.toFinset.card:ℝ)=lowerCommonM₀ n-3*(i:ℝ) ∧
      G.toFinset.Nonempty ∧ (∀ e ∈ G, e.1 < e.2 ∧ e.2 < n) ∧
      (∀ e ∈ G,
        (1-δ)*(n*((lowerCommonM₀ n-3*(i:ℝ))/lowerCommonM₀ n)^2) ≤ ((trackingWedges T G e).card:ℝ) ∧
        ((trackingWedges T G e).card:ℝ) ≤ (1+δ)*(n*((lowerCommonM₀ n-3*(i:ℝ))/lowerCommonM₀ n)^2))
  terminalPool : ∀ G, base (lowerCommonSteps n) G → ∀ t, Eligible G t → t ∈ T
  wheelCounts : ∀ G, base (lowerCommonSteps n) G → ∀ x : GraphVertex G, ∀ b : ℕ, b+3 ≤ sharedWheelOrder →
    ((motifLive (Finset.univ : Finset (WheelEmbedding n b x.1)) wheelRequired G).card:ℝ) ≤
      (1+(n:ℝ)^(-u))*(lowerCommonD n)^(b+3)

theorem shared_enhanced_guard_graph_data {n : ℕ} (c u δ : ℝ) (T : Finset Offer) (g : Graph)
    (base : ℕ → Graph → Prop) (hB : SharedCutBaseData n u δ T g base)
    (hm : 0 < lowerCommonM₀ n-3*(lowerCommonSteps n:ℝ)) :
    CommonCutGraphData n sharedWheelOrder
      (bookSupportCap (sharedUpperRoots c n) 4 (sharedUpperDepth n)) (lowerCommonSteps n)
      u (lowerCommonD n) δ (lowerCommonM₀ n) (lowerCommonEll n) T g (sharedEnhancedGuard n base) := by
  refine ⟨hB.startNodup,hB.fullSize,hB.startLabel,⟨?_⟩,
    fun G hG => hB.terminalPool G hG.1,?_,fun G hG => hB.wheelCounts G hG.1⟩
  · intro i G hG
    obtain ⟨hi,hN,hC,hE,hLab,hRow⟩ := hB.point i G hG.1
    have hL : ∀ e ∈ G.toFinset, e.1 ∈ Finset.range n ∧ e.2 ∈ Finset.range n := by
      intro e he
      obtain ⟨h1,h2⟩ := hLab e (List.mem_toFinset.mp he)
      exact ⟨Finset.mem_range.mpr (h1.trans h2),Finset.mem_range.mpr h2⟩
    have hh : (i:ℝ) ≤ (lowerCommonSteps n:ℝ) := by exact_mod_cast hi
    have hm₀ : 0 < lowerCommonM₀ n := by linarith [Nat.cast_nonneg (α:=ℝ) (lowerCommonSteps n)]
    have hp : 0 ≤ (lowerCommonM₀ n-3*(i:ℝ))/lowerCommonM₀ n := div_nonneg (by linarith) hm₀.le
    refine ⟨hi,hN,hC,hE,fun e he => (hLab e he).1,hRow,?_⟩
    intro U _ _
    exact all_induced_bounds_of_no_labeled_failure _ _ _ _ _ _ hi (sq_nonneg _) hp hL hG.2 U
  · intro G hG e he
    exact ((hB.point _ G hG.1).2.2.2.2.1 e (List.mem_toFinset.mp he)).2

end
end JSP960.BookJointSurvival.Timeline
