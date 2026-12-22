module

public import BookPrivateCavitySameMStaticPositiveT4RelabelPair
public import Mathlib.Data.Finset.Powerset
public import CriticalQueryTrueResidualForestNativeSixMoment
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookJointSurvival JSP960.BookPrivateCavity JSP960.CodegreeMomentAssembly
open Finset Filter JSP960.BookJointSurvival.Timeline
noncomputable section

def t4EdgeChooseMean (n k : ℕ) : ℝ :=
  let T := physicalCompleteOffers n
  let G := physicalCompleteGraph n
  JSP960.BookSingleSurvival.PrefixMixture.mean (actualRankLaw T)
    (fun r => ((actualRankTerminal T G r).length.choose k:ℝ))

theorem t4_edge_choose_mean_sum (n k : ℕ) :
    t4EdgeChooseMean n k = ∑ F∈(physicalCompleteEdges n).powersetCard k,t4OriginalPositive n F := by
  classical
  let T := physicalCompleteOffers n
  let G := physicalCompleteGraph n
  let A := fun r => actualRankTerminal T G r
  have hV (r : ActualRank T) : (A r).toFinset⊆physicalCompleteEdges n := by
    intro e he
    exact mem_toList.mp (mem_of_mem_scan _ G (List.mem_toFinset.mp he))
  have hN (r : ActualRank T) : (A r).Nodup := scan_nodup _ G (Finset.nodup_toList _)
  have he (r : ActualRank T) :
      ((A r).length.choose k:ℝ)=
        ∑ F∈(physicalCompleteEdges n).powersetCard k,bit (t4SeedHit F (A r)) := by
    have hB (F : Finset Edge) :
        bit (t4SeedHit F (A r))=if F⊆(A r).toFinset then 1 else 0 := by
      simp only [bit,t4SeedHit_spec]
    simp only [hB,←sum_filter,sum_const,nsmul_eq_mul,mul_one]
    rw [show ((physicalCompleteEdges n).powersetCard k).filter
        (fun F=>F⊆(A r).toFinset)=(A r).toFinset.powersetCard k by
      ext F
      simp only [mem_filter,mem_powersetCard]
      exact ⟨fun h=>⟨h.2,h.1.2⟩,fun h=>⟨⟨h.1.trans (hV r),h.2⟩,h.1⟩⟩]
    rw [card_powersetCard,List.toFinset_card_of_nodup (hN r)]
  unfold t4EdgeChooseMean
  change JSP960.BookSingleSurvival.PrefixMixture.mean (actualRankLaw T) (fun r=>((A r).length.choose k:ℝ))=_
  simp only [he]
  exact first_eq_query_sum (actualRankLaw T) _ (fun r F=>t4SeedHit F (A r))
theorem t4_choose_support_labels (F : Finset Edge) (k : ℕ) (hk : F.card=k) :
    ∃ labels : Fin (k+k)→ℕ,
      ∀ e∈F,e.1∈univ.image labels ∧ e.2∈univ.image labels := by
  classical
  let u : {e // e∈F}≃Fin k := Fintype.equivFinOfCardEq (by simp [hk])
  let f : Fin k⊕Fin k→ℕ := Sum.elim (fun i=>(u.symm i).val.1) (fun i=>(u.symm i).val.2)
  let z : Fin k⊕Fin k≃Fin (k+k) := finSumFinEquiv
  refine ⟨f∘z.symm,?_⟩
  intro e he
  constructor
  · exact mem_image.mpr ⟨z (.inl (u ⟨e,he⟩)),mem_univ _,by simp [f]⟩
  · exact mem_image.mpr ⟨z (.inr (u ⟨e,he⟩)),mem_univ _,by simp [f]⟩

theorem t4_choose_probability_upper (k : ℕ) (hk : 2≤k)
    (hRange : ((k:ℝ)+55)*sharedCutEta<1/2) (τ : ℝ) (hτ : 0<τ) :
    ∀ᶠ n : ℕ in Filter.atTop,
      t4EdgeChooseMean n k ≤ ((n.choose 2).choose k:ℝ)*((1+τ)*(t4Nominal n)^k) := by
  classical
  filter_upwards [t4_uniform_fixed_template_positive k (k+k) hk hRange τ hτ] with n hn
  rw [t4_edge_choose_mean_sum]
  have hSlot (F : Finset Edge) (hF : F ∈ (physicalCompleteEdges n).powersetCard k) :
      t4OriginalPositive n F ≤ (1+τ)*(t4Nominal n)^k := by
    obtain ⟨hSub,hCard⟩ := mem_powersetCard.mp hF
    by_cases ht : ∀ t : Offer, ¬faceEdges t⊆F
    · obtain ⟨labels,hLabels⟩ := t4_choose_support_labels F k hCard
      have h : ∀ e∈F,e∈physicalCompleteGraph n := fun e he => mem_toList.mpr (hSub he)
      have hU := (abs_lt.mp (hn F hCard h ht labels hLabels)).2
      have h0 : 0 ≤ (t4Nominal n)^k := by unfold t4Nominal; positivity
      by_cases hp : 0 < (t4Nominal n)^k
      · exact ((div_lt_iff₀ hp).mp (by linarith)).le
      · have hp0 : (t4Nominal n)^k=0 := le_antisymm (le_of_not_gt hp) h0
        rw [hp0,mul_zero]
        exfalso
        have hn0 : n=0 := by
          by_contra hnZ
          have : 0<(n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hnZ
          have hp' : 0<(t4Nominal n)^k := by unfold t4Nominal; positivity
          exact hp hp'
        subst n
        simp [physicalCompleteEdges] at hSub
        simp [hSub] at hCard
        omega
    · push Not at ht
      obtain ⟨t,ht⟩ := ht
      rw [JSP960.CriticalQuery.FixedSample.forest_native_template_triangle_zero n F t ht]
      unfold t4Nominal
      positivity
  have h := sum_le_sum hSlot
  simpa only [sum_const,nsmul_eq_mul,card_powersetCard,physicalCompleteEdges_card] using h
theorem t4_choose_two_probability_lower (τ : ℝ) (hτ : 0<τ) :
    ∀ᶠ n : ℕ in atTop,
      ((n.choose 2).choose 2:ℝ)*((1-τ)*(t4Nominal n)^2) ≤ t4EdgeChooseMean n 2 := by
  classical
  filter_upwards [t4_uniform_fixed_template_positive 2 4 (by decide)
    (by norm_num [sharedCutEta]) τ hτ, eventually_ge_atTop (1:ℕ)] with n hn hn1
  rw [t4_edge_choose_mean_sum]
  have hSlot (F : Finset Edge) (hF : F ∈ (physicalCompleteEdges n).powersetCard 2) :
      (1-τ)*(t4Nominal n)^2 ≤ t4OriginalPositive n F := by
    obtain ⟨hSub,hCard⟩ := mem_powersetCard.mp hF
    obtain ⟨labels,hLabels⟩ := t4_choose_support_labels F 2 hCard
    have h : ∀ e∈F,e∈physicalCompleteGraph n := fun e he=>mem_toList.mpr (hSub he)
    have hTF (t : Offer) : ¬faceEdges t⊆F := by
      intro hs
      have hh := card_le_card hs
      rw [faceEdges_card,hCard] at hh
      omega
    have hL := (abs_lt.mp (hn F hCard h hTF labels hLabels)).1
    have hn0 : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
    have hp : 0<(t4Nominal n)^2 := by unfold t4Nominal; positivity
    exact ((lt_div_iff₀ hp).mp (by linarith)).le
  have hh := sum_le_sum hSlot
  simpa only [sum_const,nsmul_eq_mul,card_powersetCard,physicalCompleteEdges_card] using hh
end
end JSP960.BookPrivateCavity.SameM
