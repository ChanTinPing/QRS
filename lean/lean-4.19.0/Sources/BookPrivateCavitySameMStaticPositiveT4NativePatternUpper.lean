module

public import BookPrivateCavitySameMStaticPositiveT4NativeQuery
public import BookPrivateCavitySameMStaticPositiveT4Single
public import BookPrivateCavitySameMStaticPositiveQueryRelativeAdapter
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM
open Finset Filter JSP960.CodegreeMomentAssembly JSP960.BookPrivateCavity
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.RemovalTerminalLaw
open scoped BigOperators Topology Classical
noncomputable section

theorem t4_fixed_bound_host_all_upper (K : ℕ) (hK : ((K:ℝ)+55)*sharedCutEta<1/2)
    (η : ℝ) (hη : 0<η) :
    ∀ᶠ n : ℕ in atTop, ∀ F : Finset Edge,F.card≤K →
      (∀ e∈F,e∈physicalCompleteGraph n) →
      t4OriginalPositive n F≤(1+η)*(t4Nominal n)^F.card := by
  filter_upwards [t4_fixed_bound_host_upper K hK η hη,t4_original_single_positive η hη,
    eventually_ge_atTop (1:ℕ)] with n hMore hOne hn
  intro F hF hC
  by_cases h : 2≤F.card
  · exact hMore F h hF hC
  · have hcases : F.card=0 ∨ F.card=1 := by omega
    rcases hcases with h0|h1
    · rw [card_eq_zero.mp h0,card_empty,pow_zero,mul_one]
      unfold t4OriginalPositive prob
      have hE (w : ActualRank (physicalCompleteOffers n)) :
          t4SeedHit ∅ (actualRankTerminal (physicalCompleteOffers n) (physicalCompleteGraph n) w)=true :=
        (t4SeedHit_spec _ _).mpr (empty_subset _)
      simp only [hE,bit,ite_true,mul_one]
      rw [(actualRankLaw (physicalCompleteOffers n)).total]
      linarith
    · obtain ⟨e,he⟩ := card_eq_one.mp h1
      have hE : e∈physicalCompleteEdges n := by
        have he0 : e∈physicalCompleteGraph n := hC e (by simp [he])
        simpa [physicalCompleteGraph] using he0
      have heOrd := mem_physicalCompleteEdges.mp hE
      have heq : edge e.1 e.2=e := edge_of_le heOrd.1.le
      have hh := hOne e.1 e.2 (heOrd.1.trans heOrd.2) heOrd.2 heOrd.1.ne
      rw [heq,←he] at hh
      rw [h1,pow_one]
      have hp : 0<t4Nominal n := by unfold t4Nominal; positivity
      have hd : t4OriginalPositive n F/t4Nominal n < 1+η := by
        linarith only [(abs_lt.mp hh).2]
      exact ((div_lt_iff₀ hp).mp hd).le

theorem t4_actual_carrier_pattern_upper
    {W : ℕ→Type*} [∀ i,Fintype (W i)] [∀ i,DecidableEq (W i)]
    (hInf : Tendsto (fun i=>Fintype.card (W i)) atTop atTop)
    (e : ℕ) (hK : ((2*e:ℕ)+55:ℝ)*sharedCutEta<1/2) (η : ℝ) (hη : 0<η) :
    ∀ᶠ i in atTop,
      boundedPositiveTerminalUpper (fun G : StaticParityGraphType (W i) ((Fintype.card (W i)+1)%2) =>G.1)
        (actualPhysicalStaticMass (W i)) e t4FreeB η := by
  have hN : Tendsto (fun i=>Fintype.card (W i)+2) atTop atTop :=
    (tendsto_add_atTop_nat 2).comp hInf
  filter_upwards [hN.eventually (t4_fixed_bound_host_all_upper (2*e) hK η hη)] with i hT
  intro H hH hRank _
  obtain ⟨rank,hR⟩ := hRank
  let n := Fintype.card (W i)+2
  let f := (staticCarrierRelabel (W i)).toEmbedding
  let F := t4PhysicalEdges f H
  have hCard : F.card=H.card := t4PhysicalEdges_card f H rank hR
  rw [t4_native_hostHit_exact]
  have hB := hT F (hCard.symm ▸ hH) (t4PhysicalEdges_complete f H rank hR)
  rw [hCard,t4_free_nominal_pow _ (by omega)] at hB
  simpa only [Fintype.card_sum,Fintype.card_bool] using hB

end
end JSP960.BookPrivateCavity.SameM
