module

public import RemovalTerminalLawEarlyTrackingBFLRoleSideFeedback
public import RemovalTerminalLawEarlyTrackingBFLRoleFanData
@[expose] public section

namespace JSP960.RemovalTerminalLaw
open TerminalInvariants RemovalProcess BookPrivateCavity BookJointSurvival

set_option maxHeartbeats 2500000 in
theorem bflRole_fan_terminal_before_exit_from_box
    {N M : ℕ} (hM : 3≤M) (p ζ : ℕ→ℝ) (z : TrackingState)
    (P U : LadderState) (hP : LadderGood P) (hU : LadderGood U)
    {j : ℕ} (F : ForwardSideFan j) (I : Finset ℕ) (σ : ℕ→ℕ)
    (G : BFLSideRoleGeometry P U I σ)
    (hI : F.RootCompatible I)
    (hEdges : forwardCoreTests U I=F.edges)
    (hCover : I∪(Finset.univ : Finset (Fin (j+1))).image F.label=Finset.range (U.last+1))
    (a b : Fin N) (hab : a≠b) (T : Finset Offer) (ed : ℕ)
    (he : (ed,P.last)∈P.edges) (he' : ed+1=P.last)
    (hT : ∀ t,t∈T ↔ faceVerts t⊆Finset.range N) (hg : ∀ e∈z.graph,e.1<e.2)
    (w v : List LadderLetter) (hW : BFLBoundedWord M w) (hV : BFLBoundedWord M v)
    (hC : BFLBoundedWord M (v++[.one]))
    (hw : ladderRun emptyLadder w=some U) (hv : ladderRun emptyLadder v=some P)
    (hWidth : ∀ l,BFLBoundedWord M l→ζ z.index*(l.length:ℝ)*(3:ℝ)^(3*M)≤1/512)
    (hLength : (v++[LadderLetter.one]).length=w.length-M+2)
    (hCount : escapeCount (v++[LadderLetter.one])=escapeCount w+1)
    (hML : M≤w.length)
    (κ r η sign : ℝ) (hsign : |sign|=1)
    (hp : 0<p z.index) (hζ : 0<ζ z.index) (hr : 0≤r) (hη : 0≤η)
    (hκ : (N:ℝ)*(p z.index)^2≤(257/256:ℝ)*κ)
    (hGood : ∀ j∈bflStripCatalogue N M,bflPhysicalStripScore N M p ζ j z<1)
    (hX : ∀ e∈z.graph,|((trackingWedges T z.graph e).card:ℝ)-κ|≤r)
    (hBoxes : ∀ rho : ℕ→Fin N, Set.InjOn rho I →
      |((fullSideLadderRoster U hU I rho z.graph).card:ℝ)-(N:ℝ)^(j+1)*(p z.index)^F.edges.card|
        ≤η*((N:ℝ)^(j+1)*(p z.index)^F.edges.card)) :
    let W := (bflRootedCopies U hU.1 N a b z.graph:ℝ)
    let B := bflSignedWeight M w.length (escapeCount w)*ζ z.index*bflTemplateScale N (p z.index) U
    let q := (N:ℝ)*(p z.index)^2
    ∃ L : ℝ,|bflRoleNumerator U hU.1 N a b T z.graph (σ ed,σ P.last)-κ*W-L|≤
      2*r*η*bflTemplateScale N (p z.index) U+((P.last+1:ℝ)+|κ-q|)*W ∧
      -(1+(1/64:ℝ))*κ*B/3≤sign*L := by
  classical
  let V := (N:ℝ)^(j+1)*(p z.index)^F.edges.card
  have hScale : bflTemplateScale N (p z.index) P*V=bflTemplateScale N (p z.index) U := by
    simpa [V] using bflRole_side_probability_scale_matched F I hI P U U hP hU σ G [] rfl
      hCover hEdges N (p z.index)
  have hWidth' : ∀ l∈({w,v}:Finset (List LadderLetter)),
      ζ z.index*(l.length:ℝ)*(3:ℝ)^(3*M)≤1/512 := by
    intro l hl
    simp only [Finset.mem_insert,Finset.mem_singleton] at hl
    rcases hl with rfl|rfl
    · exact hWidth _ hW
    · exact hWidth _ hV
  have hWeight := bflRole_fan_proxy_weight M hM w v hW hML hLength hCount
  have hV0 : 0≤V := by unfold V; positivity
  apply bflRole_side_terminal_before_exit hM p ζ z P U hP hU I σ G a b hab T ed he he'
    hT hg w v hW ‹BFLBoundedWord M v› hC hw hv hWidth' hWeight κ r η V sign
    hsign hp hζ hr hη hV0 hκ hScale hGood hX
  intro f hf
  have hFinj := ((bflRootedCopies_mem_iff P hP.1 N a b z.graph f).mp hf).1
  have hRinj := sideRoleChooseRoot_injective P σ G.injective f hFinj
  rw [G.rootImage] at hRinj
  exact hBoxes _ hRinj

end JSP960.RemovalTerminalLaw
