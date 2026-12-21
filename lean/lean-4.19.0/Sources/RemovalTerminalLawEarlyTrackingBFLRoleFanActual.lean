module

public import RemovalTerminalLawEarlyTrackingBFLRoleFanApplication
public import RemovalTerminalLawEarlyTrackingBFLRoleFanRegularReal
public import RemovalTerminalLawEarlyTrackingBFLRoleFanExceptionalReal
public import BookPrivateCavityBFLActualSideFamily
@[expose] public section

namespace JSP960.RemovalTerminalLaw
open TerminalInvariants RemovalProcess BookPrivateCavity BookJointSurvival

theorem bflRole_side_geometry_size {P U : LadderState} {I : Finset ℕ} {σ : ℕ→ℕ}
    (G : BFLSideRoleGeometry P U I σ) : P.last≤U.last := by
  have hI : I⊆Finset.range (U.last+1) := by
    intro x hx
    rw [←G.rootImage] at hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (G.bound i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))))
  have hCard : I.card=P.last+1 := by
    rw [←G.rootImage,Finset.card_image_iff.mpr G.injective,Finset.card_range]
  have H := Finset.card_le_card hI
  rw [hCard,Finset.card_range] at H
  omega

set_option maxHeartbeats 5000000 in
theorem bflRole_actual_fan_terminal
    {N M : ℕ} (hM : 3≤M) (ζ : ℕ→ℝ) (z : TrackingState)
    (a b : Fin N) (hab : a≠b) (T : Finset Offer)
    (hT : ∀ u,u∈T ↔ faceVerts u⊆Finset.range N) (hg : ∀ e∈z.graph,e.1<e.2)
    (w f : List LadderLetter) (t : LadderState) (ht : LadderGood t)
    (hW : BFLBoundedWord M w) (hwr : ladderRun emptyLadder w=some t)
    (hf : 0<f.length) (hFan : w++[.zero]=f++fanBlock f M)
    (hmax : ¬bflOuterMaximal M w) (hmark : w[f.length-1]?≠some .escape)
    (κ r η sign : ℝ) (hsign : |sign|=1) (hp : 0<sharedBFLp N z.index) (hζ : 0<ζ z.index) (hr : 0≤r)
    (hκ : (N:ℝ)*(sharedBFLp N z.index)^2≤(257/256:ℝ)*κ)
    (hWidth : ∀ l,BFLBoundedWord M l→ζ z.index*(l.length:ℝ)*(3:ℝ)^(3*M)≤1/512)
    (hGood : ∀ j∈bflStripCatalogue N M,bflPhysicalStripScore N M (sharedBFLp N) ζ j z<1)
    (hX : ∀ e∈z.graph,|((trackingWedges T z.graph e).card:ℝ)-κ|≤r)
    (hi : z.index≤sharedBFLH N) (hSide : ¬sharedBFLSideBad M N η z) :
    let W := (bflRootedCopies t ht.1 N a b z.graph:ℝ)
    let S := bflTemplateScale N (sharedBFLp N z.index) t
    let B := bflSignedWeight M w.length (escapeCount w)*ζ z.index*S
    let q := (N:ℝ)*(sharedBFLp N z.index)^2
    ∃ F : ℝ,|bflRoleNumerator t ht.1 N a b T z.graph (f.length,t.last)-κ*W-F|≤
      2*r*(N:ℝ)^(-η)*S+((t.last+1:ℝ)+|κ-q|)*W ∧ -(1+(1/64:ℝ))*κ*B/3≤sign*F := by
  let p := sharedBFLp N
  let ε := (N:ℝ)^(-η)
  have hε : 0≤ε := by unfold ε; positivity
  have hLen : w.length≤3*M-1 := by
    rcases hW.2.2 with ⟨_,L⟩|⟨_,L,_⟩|⟨_,L,_⟩ <;> omega
  dsimp only
  by_cases hKey : 3≤f.length ∧ f[f.length-3]?=some .escape
  · obtain ⟨u,v,hShape,hL,hv,hRun,G,he,he',hs₁,hs₂,hV,hChild,hvP,hlen,hcount,hml⟩ :=
      bflRole_exceptional_terminal_fan_data M hM w f t hW hwr hmax hKey hFan
    let P := exceptionalRoleProxy v
    let I := exceptionalRoleRoots v.last (M-3)
    let σ := exceptionalRoleTargetLabel v.last (M-3)
    let F := exceptionalForwardSideFan v.last (M-3)
    have hvG := (ladderRun_good_count _ _ _ (by simp [LadderGood,emptyLadder]) hv).1
    have hPG := (ladderRun_good_count _ _ _ (by simp [LadderGood,emptyLadder]) hvP).1
    have hChart := bflRole_exceptional_pinned_chart v t (M-3) hvG hRun
    have hUL : u.length≤3*M-1 := by
      have H := congrArg List.length hShape
      simp at H
      omega
    have H := bflRole_fan_terminal_before_exit_from_box hM p ζ z P t hPG ht F I σ G
      hChart.2.2.1 hChart.2.2.2.1 hChart.2.2.2.2 a b hab T (v.last+1) he he'
      hT hg w (u++[.escape,.escape]) hW hV (by simpa [List.append_assoc] using hChild) hwr hvP hWidth
      (by simpa [List.append_assoc] using hlen) (by simpa [List.append_assoc] using hcount) hml
      κ r ε sign hsign hp hζ hr hε hκ hGood hX
      (fun R hR => (sharedBFL_exceptionalSide_box z u v t hUL hv hRun ht R hR hi hSide).le)
    dsimp only at H
    change σ (v.last+1)=f.length at hs₁
    change σ P.last=t.last at hs₂
    rw [hs₁,hs₂] at H
    obtain ⟨L,hA,hB⟩ := H
    refine ⟨L,hA.trans ?_,hB⟩
    have hsz : (P.last:ℝ)≤t.last := by exact_mod_cast bflRole_side_geometry_size G
    gcongr
  · obtain ⟨u,c,v,s,b₀,hShape,hc,hL,hv,hStep,hRun,h2,hb,hO,htRun,G,he,he',hs₁,hs₂,
      hV,hChild,hvP,hlen,hcount,hml⟩ :=
      bflRole_regular_terminal_fan_data M hM w f t hW hwr hf hmax hKey hFan hmark
    let P := regularRoleProxy v
    let I := regularRoleRoots v.last (M-2)
    let σ := regularRoleTargetLabel v.last (M-2)
    let F := regularForwardSideFan s.last b₀ (M-2) h2 hb
    have hPG := (ladderRun_good_count _ _ _ (by simp [LadderGood,emptyLadder]) hvP).1
    have hn : u++[c]≠[] := by simp
    have hSL : v.last+1=s.last := (ladderStep_good_count _ _ _
      (ladderRun_good_count _ _ _ (by simp [LadderGood,emptyLadder]) hv).1 hStep).2.1.symm
    have hI : regularRoleRoots (s.last-1) (M-2)=I := by
      rw [show s.last-1=v.last by omega]
    have hChart := bflRole_regular_pinned_chart (u++[c]) s t (M-2) b₀ hRun hn hb hO htRun
    dsimp only at hChart
    rw [hI] at hChart
    have hUL : (u++[c]).length≤3*M-1 := by
      have H := congrArg List.length hShape
      simp at H ⊢
      omega
    have H := bflRole_fan_terminal_before_exit_from_box hM p ζ z P t hPG ht F I σ G
      hChart.2.2.1 hChart.2.2.2.1 hChart.2.2.2.2 a b hab T v.last he he'
      hT hg w (u++[.escape]) hW hV (by simpa [List.append_assoc] using hChild) hwr hvP hWidth
      (by simpa [List.append_assoc] using hlen) (by simpa [List.append_assoc] using hcount) hml
      κ r ε sign hsign hp hζ hr hε hκ hGood hX (by
        intro R hR
        have H := sharedBFL_regularSide_box z (u++[c]) s t b₀ hUL hRun hn hb hO htRun ht R
          (by simpa only [hI] using hR) hi hSide
        dsimp only at H
        rw [hI] at H
        exact H.le)
    dsimp only at H
    change σ v.last=f.length at hs₁
    change σ P.last=t.last at hs₂
    rw [hs₁,hs₂] at H
    obtain ⟨L,hA,hB⟩ := H
    refine ⟨L,hA.trans ?_,hB⟩
    have hsz : (P.last:ℝ)≤t.last := by exact_mod_cast bflRole_side_geometry_size G
    gcongr

end JSP960.RemovalTerminalLaw
