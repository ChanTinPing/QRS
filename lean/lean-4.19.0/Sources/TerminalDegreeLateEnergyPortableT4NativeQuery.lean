module

public import BookPrivateCavitySameMStaticPositiveT4NativeQuery
public import TerminalDegreeLateEnergyPortableT4AllSizes
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open Finset Filter JSP960.CriticalQuery.FixedSample JSP960.CodegreeMomentAssembly
open JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.RemovalTerminalLaw Reservoir
open scoped BigOperators Topology Classical
noncomputable section


set_option maxHeartbeats 2200000
theorem t4_fixed_bound_host_upper_portable (K : ℕ) 
    (η : ℝ) (hη : 0<η) :
    ∀ᶠ n : ℕ in atTop, ∀ (F : Finset Edge),2≤F.card → F.card≤K →
      (∀ e∈F,e∈physicalCompleteGraph n) →
      t4OriginalPositive n F≤(1+η)*(t4Nominal n)^F.card := by
  classical
  let P (k n : ℕ) := 2≤k → k≤K → ∀ (F : Finset Edge),F.card=k →
      (∀ e∈F,e∈physicalCompleteGraph n) →
      t4OriginalPositive n F≤(1+η)*(t4Nominal n)^k
  have hP (k : ℕ) : ∀ᶠ n : ℕ in atTop, P k n := by
    by_cases hk : 2≤k ∧ k≤K
    · filter_upwards [t4_uniform_any_fixed_template_positive k (k+k) hk.1 η hη,
        eventually_ge_atTop (1:ℕ)] with n hn hN _ _ F hF hC
      by_cases hTF : ∀ t : Offer,¬faceEdges t⊆F
      · obtain ⟨labels,hLabel⟩ := t4_choose_support_labels F k hF
        have hUp := (abs_lt.mp (hn F hF hC hTF labels hLabel)).2
        have hn0 : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
        have hp : 0<(t4Nominal n)^k := by unfold t4Nominal; positivity
        exact ((div_lt_iff₀ hp).mp (by linarith only [hUp])).le
      · push Not at hTF
        obtain ⟨t,ht⟩ := hTF
        rw [forest_native_template_triangle_zero n F t ht]
        unfold t4Nominal
        positivity
    · exact Eventually.of_forall fun _ h1 h2=>False.elim (hk ⟨h1,h2⟩)
  have hAll := (eventually_all_finset (range (K+1)) (p:=P)).mpr (fun k _=>hP k)
  filter_upwards [hAll] with n hn F h2 h12 hC
  exact hn F.card (mem_range.mpr (by omega)) h2 h12 F rfl hC


theorem t4_actual_carrier_host_upper_portable
    {W : ℕ→Type*} [∀ i,Fintype (W i)] [∀ i,DecidableEq (W i)]
    (hInf : Tendsto (fun i=>Fintype.card (W i)) atTop atTop)
    (K : ℕ)  (η : ℝ) (hη : 0<η) :
    ∀ᶠ i in atTop,∀ H : Finset ((W i⊕Bool)×(W i⊕Bool)),2≤H.card → H.card≤K →
      (∃ rank : W i⊕Bool→ℕ,∀ e∈H,rank e.1<rank e.2) →
      weightedTest (actualPhysicalStaticMass (W i)) (fun G=>positiveHostHit G.1 H)≤
        (1+η)*(t4Nominal (Fintype.card (W i)+2))^H.card := by
  have hN : Tendsto (fun i=>Fintype.card (W i)+2) atTop atTop :=
    (tendsto_add_atTop_nat 2).comp hInf
  filter_upwards [hN.eventually (t4_fixed_bound_host_upper_portable K η hη)] with i hF
  intro H hLo hHi ⟨rank,hRank⟩
  let f := (staticCarrierRelabel (W i)).toEmbedding
  have hCard := t4PhysicalEdges_card f H rank hRank
  rw [t4_native_hostHit_exact,←hCard]
  exact hF (t4PhysicalEdges f H) (hCard.symm ▸ hLo) (hCard.symm ▸ hHi)
    (t4PhysicalEdges_complete f H rank hRank)

theorem t4_actual_carrier_host_relative_portable
    {W : ℕ→Type*} [∀ i,Fintype (W i)] [∀ i,DecidableEq (W i)]
    (hInf : Tendsto (fun i=>Fintype.card (W i)) atTop atTop) (k : ℕ) (hk : 2≤k)
     (η : ℝ) (hη : 0<η) :
    ∀ᶠ i in atTop,∀ H : Finset ((W i⊕Bool)×(W i⊕Bool)),H.card=k →
      (∃ rank : W i⊕Bool→ℕ,∀ e∈H,rank e.1<rank e.2) →
      (∀ x y z,x≠y → y≠z → x≠z → t4UnderlyingAdj H x y → t4UnderlyingAdj H y z → ¬t4UnderlyingAdj H x z) →
      |weightedTest (actualPhysicalStaticMass (W i)) (fun G=>positiveHostHit G.1 H)/
        (t4Nominal (Fintype.card (W i)+2))^k-1|<η := by
  have hN : Tendsto (fun i=>Fintype.card (W i)+2) atTop atTop :=
    (tendsto_add_atTop_nat 2).comp hInf
  filter_upwards [hN.eventually (t4_uniform_any_fixed_template_positive k (k+k) hk η hη)] with i hF
  intro H hH ⟨rank,hRank⟩ hFree
  let f := (staticCarrierRelabel (W i)).toEmbedding
  let E := t4PhysicalEdges f H
  have hCard : E.card=k := (t4PhysicalEdges_card f H rank hRank).trans hH
  have hTF : ∀ t : Offer,¬faceEdges t⊆E := t4PhysicalEdges_triangleFree f H hFree
  obtain ⟨labels,hLabels⟩ := t4_choose_support_labels E k hCard
  rw [t4_native_hostHit_exact]
  exact hF E hCard (t4PhysicalEdges_complete f H rank hRank) hTF labels hLabels

end
end JSP960.BookPrivateCavity.SameM
