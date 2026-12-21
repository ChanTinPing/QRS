module

public import BookPrivateCavitySameMStaticPositiveT4FixedRate
public import BookPrivateCavitySameMStaticPositiveT4Single
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookJointSurvival JSP960.BookPrivateCavity JSP960.CodegreeMomentAssembly
open Finset Filter JSP960.BookJointSurvival.Timeline
noncomputable section
theorem t4_choose_probability_upper_rate (k : ℕ) (hk : 2≤k)
        (hk6 : k≤6) :
    ∀ᶠ n : ℕ in Filter.atTop,
      t4EdgeChooseMean n k ≤ ((n.choose 2).choose k:ℝ)*((1+t4FixedUpperC k (k+k)*t4FixedRateT n)*(t4Nominal n)^k) := by
  classical
  filter_upwards [t4_template_two_sided_power k (k+k) hk hk6,eventually_ge_atTop (1:ℕ)] with n hn hn1
  rw [t4_edge_choose_mean_sum]
  have hSlot (F : Finset Edge) (hF : F ∈ (physicalCompleteEdges n).powersetCard k) :
      t4OriginalPositive n F ≤ (1+t4FixedUpperC k (k+k)*t4FixedRateT n)*(t4Nominal n)^k := by
    obtain ⟨hSub,hCard⟩ := mem_powersetCard.mp hF
    by_cases ht : ∀ t : Offer, ¬faceEdges t⊆F
    · obtain ⟨labels,hLabels⟩ := t4_choose_support_labels F k hCard
      have h : ∀ e∈F,e∈physicalCompleteGraph n := fun e he => mem_toList.mpr (hSub he)
      have hU := (hn F hCard h ht labels hLabels).2
      have hn0 : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
      have hp : 0<(t4Nominal n)^k := by unfold t4Nominal; positivity
      exact (div_le_iff₀ hp).mp hU
    · push_neg at ht
      obtain ⟨t,ht⟩ := ht
      rw [JSP960.CriticalQuery.FixedSample.forest_native_template_triangle_zero n F t ht]
      unfold t4Nominal t4FixedUpperC t4FixedRateK t4FixedRateT t4CutErrorConstant
      have hK : 0≤(4:ℝ)^k-1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
      positivity
  have h := sum_le_sum hSlot
  simpa only [sum_const,nsmul_eq_mul,card_powersetCard,physicalCompleteEdges_card] using h

theorem t4_choose_two_probability_lower_rate :
    ∀ᶠ n : ℕ in atTop,
      ((n.choose 2).choose 2:ℝ)*((1-t4FixedLowerC 2 4*t4FixedRateT n)*(t4Nominal n)^2) ≤ t4EdgeChooseMean n 2 := by
  classical
  filter_upwards [t4_template_two_sided_power 2 4 (by decide) (by decide), eventually_ge_atTop (1:ℕ)] with n hn hn1
  rw [t4_edge_choose_mean_sum]
  have hSlot (F : Finset Edge) (hF : F ∈ (physicalCompleteEdges n).powersetCard 2) :
      (1-t4FixedLowerC 2 4*t4FixedRateT n)*(t4Nominal n)^2 ≤ t4OriginalPositive n F := by
    obtain ⟨hSub,hCard⟩ := mem_powersetCard.mp hF
    obtain ⟨labels,hLabels⟩ := t4_choose_support_labels F 2 hCard
    have h : ∀ e∈F,e∈physicalCompleteGraph n := fun e he=>mem_toList.mpr (hSub he)
    have hTF (t : Offer) : ¬faceEdges t⊆F := by
      intro hs
      have hh := card_le_card hs
      rw [faceEdges_card,hCard] at hh
      omega
    have hL := (hn F hCard h hTF labels hLabels).1
    have hn0 : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
    have hp : 0<(t4Nominal n)^2 := by unfold t4Nominal; positivity
    exact (le_div_iff₀ hp).mp hL
  have hh := sum_le_sum hSlot
  simpa only [sum_const,nsmul_eq_mul,card_powersetCard,physicalCompleteEdges_card] using hh
theorem t4_choose_scaled_upper_rate (k : ℕ) (hk : 2≤k)
        (hk6 : k≤6) :
    ∀ᶠ n : ℕ in atTop,
      t4EdgeChooseMean n k≤(1+t4FixedUpperC k (k+k)*t4FixedRateT n)*(t4MeanScale n)^k/(k.factorial:ℝ) := by
  filter_upwards [t4_choose_probability_upper_rate k hk hk6] with n hn
  refine hn.trans ?_
  have hM : ((n.choose 2).choose k:ℝ) ≤ (n.choose 2:ℝ)^k/(k.factorial:ℝ) := by
    exact Nat.choose_le_pow_div k (n.choose 2)
  have hmul := mul_le_mul_of_nonneg_right hM (show 0≤(1+t4FixedUpperC k (k+k)*t4FixedRateT n)*(t4Nominal n)^k by
    unfold t4Nominal t4FixedUpperC t4FixedRateK t4FixedRateT t4CutErrorConstant
    have hK : 0≤(4:ℝ)^k-1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
    positivity)
  convert hmul using 1
  unfold t4MeanScale
  rw [mul_pow]
  ring


end
end JSP960.BookPrivateCavity.SameM
