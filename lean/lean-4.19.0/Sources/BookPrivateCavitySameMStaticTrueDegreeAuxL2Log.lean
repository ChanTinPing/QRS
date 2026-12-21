module

public import BookPrivateCavitySameMStaticTrueDegreeAuxL2
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookSingleSurvival.IntegerCut
open Filter
open scoped BigOperators Classical Topology
noncomputable section
universe u

theorem degree_aux_true_logtemplate_L2 {a c : ℝ}
    (hc : 0<c) (hca : 6*c≤a) (hcw : 6*c≤2*sharedCutEta) (hcm : 6*c≤1/2)
    (K : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ h≤lowerCommonSteps N,∀ {ι : Type u} (A : Finset ι) (F : ι→Finset Edge) (s : ℕ),
    ∀ B : ℝ,
    (∀ j∈A,F j⊆(physicalCompleteGraph N).toFinset ∧ (F j).card=s) →
    2*(s:ℝ)≤K*(Real.log (N:ℝ))^2 →
    let p := degreeAuxMass N h/degreeAuxMass N 0
    let ν := (A.card:ℝ)*p^(s:ℝ)
    (∑ j∈A,∑ j'∈A,p^((F j∪F j').card:ℝ))≤ν^2+B →
    guardedHostMean (physicalCompleteOffers N) (t4ActualGood N a)
      (fun G=>(degreeAuxTemplateCount A F G-ν)^2) h 0 (physicalCompleteGraph N)
      ≤4*(N:ℝ)^(-c)*ν^2+(1+2*(N:ℝ)^(-c))*B := by
  filter_upwards [degree_aux_logsize_relative hc hca hcw hcm K,eventually_ge_atTop (12:ℕ)] with N hR hN
  intro h hh ι A F s B hF hs p ν hB
  have hN0 : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  obtain ⟨hp,_,_⟩ := aux_cut_log N h hN hh
  have hm : 0<degreeAuxMass N (lowerCommonSteps N) :=
    (Real.rpow_pos_of_pos hN0 (1/2)).trans_le ((integer_cut_log_and_edges
      (show 0≤sharedCutEta by norm_num [sharedCutEta])
      (show sharedCutEta≤1/2 by norm_num [sharedCutEta]) hN).1)
  have hH : 3*lowerCommonSteps N≤N.choose 2 := by
    unfold degreeAuxMass at hm
    have h : (3*(lowerCommonSteps N):ℝ)≤(N.choose 2:ℝ) := by linarith
    exact_mod_cast h
  apply degree_aux_true_template_L2 A F N (lowerCommonSteps N) h s hh hH _ p _ B hp (by positivity)
    ?_ ?_ hB
  · intro j hj
    obtain ⟨hSrc,hSize⟩:=hF j hj
    have hRj := hR h hh _ hSrc (by rw [hSize]; linarith only [hs,Nat.cast_nonneg (α:=ℝ) s])
    dsimp only at hRj
    rw [hSize] at hRj
    exact (le_div_iff₀ (Real.rpow_pos_of_pos hp _)).mp hRj.1
  · intro j hj j' hj'
    obtain ⟨hSrc,hSize⟩:=hF j hj
    obtain ⟨hSrc',hSize'⟩:=hF j' hj'
    have hU : ((F j∪F j').card:ℝ)≤2*(s:ℝ) := by
      have H := card_union_le (s:=F j) (t:=F j')
      rw [hSize,hSize'] at H
      have HH : ((F j∪F j').card:ℝ)≤(s:ℝ)+(s:ℝ) := by exact_mod_cast H
      linarith only [HH]
    have hRj := hR h hh _ (union_subset hSrc hSrc') (hU.trans hs)
    exact (div_le_iff₀ (Real.rpow_pos_of_pos hp _)).mp hRj.2
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
