module

public import BookPrivateCavitySameMStaticTrueDegreeAuxRootedPhysical
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.IntegerCut
open Filter
open scoped BigOperators Classical Topology
noncomputable section

/-- Physical, labelled, rooted 2-tree plus one extra: common-auxiliary
relative moments yield the true stopped L² estimate with no
probabilistic input and a deterministic positive overlap error. -/
theorem degree_aux_true_rooted_physical_L2 {a c : ℝ}
    (hc : 0<c) (hca : 6*c≤a) (hcw : 6*c≤2*sharedCutEta) (hcm : 6*c≤1/2)
    (K : ℝ) :
    ∀ᶠ N : ℕ in atTop,∀ h≤lowerCommonSteps N,∀ v : ℕ,∀ x : Fin N,∀ E X : Finset (ℕ×ℕ),
    (∀ e∈E∪X,e.1<e.2 ∧ e.2<v+1) →
    (∀ j,(degreeAuxIncoming E j).card≤2) → X.card≤1 →
    v≤N → 2*v*v≤N →
    2*((E∪X).card:ℝ)≤K*(Real.log (N:ℝ))^2 →
    let p := degreeAuxMass N h/degreeAuxMass N 0
    let A := degreeAuxRootRoster (0 : Fin (v+1)) x
    let ν := ((N-1).descFactorial v:ℕ)*p^((E∪X).card:ℝ)
    let b := (((v+1:ℕ):ℝ)^2/((N:ℝ)*p^2))
    b≤1/2 →
    guardedHostMean (physicalCompleteOffers N) (t4ActualGood N a)
      (fun G=>(degreeAuxTemplateCount A (degreeAuxPhysicalMotif (E∪X)) G-ν)^2)
      h 0 (physicalCompleteGraph N)
      ≤(4*(N:ℝ)^(-c)+(1+2*(N:ℝ)^(-c))*4*b)*ν^2 := by
  filter_upwards [degree_aux_true_rooted_logtemplate_L2.{0} hc hca hcw hcm K] with N hL
  intro h hh v x E X hOrd hPar hX hv hvSmall hSize p A ν b hb
  let F := degreeAuxPhysicalMotif (N:=N) (v:=v) (E∪X)
  let W (f : Fin (v+1)→Fin N) := (univ : Finset (Fin (v+1))).image f
  let m (f g : Fin (v+1)→Fin N) := (degreeAuxMatchedLabels (0 : Fin (v+1)) (W f) g).card
  have hA : A.card = (N-1).descFactorial v := by dsimp [A]; simp [degree_aux_root_roster_card]
  have hCard : (N:ℝ)^v≤2*(A.card:ℝ) := by
    rw [hA]
    exact degree_aux_descFactorial_half N v (Nat.zero_lt_of_lt x.isLt) hv hvSmall
  have hF (f : Fin (v+1)→Fin N) (hf : f∈A) := degree_aux_physical_motif_complete _ hOrd f
    ((mem_degreeAuxRootRoster _ _ _).mp hf).2
  have hC (f g : Fin (v+1)→Fin N) :
      (F f∩F g).card≤2*m f g ∧ m f g≤v := degree_aux_physical_motif_overlap E X hOrd hPar hX f g
  have hR (f : Fin (v+1)→Fin N) (j : ℕ) :
      (A.filter fun g=>m f g=j).card≤(v+1)^(2*j)*N^(v-j) := by
    have hW : (W f).card≤v+1 := by
      simpa only [W,card_univ,Fintype.card_fin] using
        (card_image_le (s:=(univ : Finset (Fin (v+1)))) (f:=f))
    have hu := degree_aux_overlap_roster_count (0 : Fin (v+1)) x (W f) A
      (fun g hg=>((mem_degreeAuxRootRoster _ _ _).mp hg).1) v j (Fintype.card_fin _) hW
    simpa only [Fintype.card_fin] using hu
  have H := hL h hh A F v (E∪X).card hF hSize hCard m (fun f _ g _=>hC f g)
    (fun f _ j _=>hR f j) hb
  rw [hA] at H
  exact H
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
