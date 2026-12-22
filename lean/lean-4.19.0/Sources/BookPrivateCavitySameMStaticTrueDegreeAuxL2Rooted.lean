module

public import BookPrivateCavitySameMStaticTrueDegreeAuxOverlapSum
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.IntegerCut
open Filter
open scoped BigOperators Classical Topology
noncomputable section
universe u

theorem degree_aux_true_rooted_logtemplate_L2 {a c : ℝ}
    (hc : 0<c) (hca : 6*c≤a) (hcw : 6*c≤2*sharedCutEta) (hcm : 6*c≤1/2)
    (K : ℝ) :
    ∀ᶠ N : ℕ in atTop,∀ h≤lowerCommonSteps N,∀ {ι : Type u} (A : Finset ι) (F : ι→Finset Edge) (v s : ℕ),
    (∀ j∈A,F j⊆(physicalCompleteGraph N).toFinset ∧ (F j).card=s) →
    2*(s:ℝ)≤K*(Real.log (N:ℝ))^2 →
    (N:ℝ)^v≤2*(A.card:ℝ) →
    ∀ (m : ι→ι→ℕ),
    (∀ f∈A,∀ g∈A,(F f∩F g).card≤2*m f g ∧ m f g≤v) →
    (∀ f∈A,∀ j≤v,(A.filter fun g=>m f g=j).card≤(v+1)^(2*j)*N^(v-j)) →
    let p := degreeAuxMass N h/degreeAuxMass N 0
    let ν := (A.card:ℝ)*p^(s:ℝ)
    let b := (((v+1:ℕ):ℝ)^2/((N:ℝ)*p^2))
    b≤1/2 →
    guardedHostMean (physicalCompleteOffers N) (t4ActualGood N a)
      (fun G=>(degreeAuxTemplateCount A F G-ν)^2) h 0 (physicalCompleteGraph N)
      ≤(4*(N:ℝ)^(-c)+(1+2*(N:ℝ)^(-c))*4*b)*ν^2 := by
  filter_upwards [degree_aux_true_logtemplate_L2.{u} hc hca hcw hcm K,
    eventually_ge_atTop (12:ℕ)] with N hL2 hN
  intro h hh ι A F v s hF hs hAv m hC hA p ν b hb
  obtain ⟨hp,hp1,_⟩ := aux_cut_log N h hN hh
  let B := 4*b*ν^2
  have hOverlap := degree_aux_overlap_weight_sum A F v s N p hp hp1 (by omega) m
    (fun f hf=>(hF f hf).2) hC hA hb
  dsimp only at hOverlap
  have hBB : (A.card:ℝ)*(N:ℝ)^v*p^((2*s:ℕ):ℝ)*(2*b)≤B := by
    dsimp [B,ν]
    rw [show ((2*s:ℕ):ℝ)=(s:ℝ)+(s:ℝ) by push_cast; ring,Real.rpow_add hp]
    have hb0 : 0≤b := by dsimp [b]; positivity
    have h := mul_le_mul_of_nonneg_left hAv
      (show 0≤(A.card:ℝ)*(p^(s:ℝ)*p^(s:ℝ))*(2*b) by positivity)
    nlinarith only [h]
  have hL := hL2 h hh A F s B hF hs (hOverlap.trans (add_le_add_right hBB _))
  refine hL.trans_eq ?_
  dsimp [B,ν]
  ring
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
