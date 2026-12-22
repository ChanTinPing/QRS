module

public import RemovalTerminalLawEarlyTrackingBFLRoleFinalPhysical
public import TerminalDegreeLateEnergyPortableAllAux
public import TerminalDegreeLateEnergyPortableDriftScalars
@[expose] public section

namespace JSP960.RemovalTerminalLaw
open TerminalInvariants RemovalProcess BookPrivateCavity BookPrivateCavity.SameM BookJointSurvival BookJointSurvival.Timeline Filter
open JSP960.BookSingleSurvival.IntegerCut
open scoped BigOperators Topology

set_option maxHeartbeats 2300000 in
theorem bflRole_outer_terminal_actual_portable {N M : ℕ} {cutoff : ℝ} (hM : 3≤M)
    (w : List LadderLetter) (s : LadderState) (hs : LadderGood s)
    (hw : BFLBoundedWord M w) (h : ladderRun emptyLadder w=some s)
    (hm : bflOuterMaximal M w) (y : ℕ) (hy : (y,s.last)∈s.edges)
    (hY : w[y-1]?≠some .escape)
    (a b : Fin N) (hab : a≠b) (z : TrackingState) (T : Finset Offer)
    (hG : ∀ e∈z.graph,e.1<e.2 ∧ e.2<N) (hnd : z.graph.Nodup)
    (hMass : degree z.graph a.val+degree z.graph b.val<z.graph.toFinset.card)
    (r η : ℝ) (hr : 0≤r) (hp : 0<sharedBFLp N z.index) (hη : 2*(N:ℝ)^(-η)≤1/2)
    (hi : z.index≤actualCut cutoff N) (hOuter : ¬portableOuterFamilyBad cutoff M N η z)
    (hrow : ∀ e∈z.graph.toFinset,
      |((trackingWedges T z.graph e).card:ℝ)-3*((liveProposals T z.graph).card:ℝ)/(z.graph.toFinset.card:ℝ)|≤r) :
    let μ := 3*((liveProposals T z.graph).card:ℝ)/(z.graph.toFinset.card:ℝ)
    let W := (bflRootedCopies s hs.1 N a b z.graph:ℝ)
    |bflRoleNumerator s hs.1 N a b T z.graph (y,s.last)-μ*W|≤
      W*r*(4*(N:ℝ)^(-η)+
        ((degree z.graph a.val+degree z.graph b.val:ℕ):ℝ)/(bflOuterRoleEdges a b z.graph).card) := by
  let C := (N:ℝ)^(bflOuterFree s.last y).card*(sharedBFLp N z.index)^(bflOuterEdges s y).card
  have hC : 0≤C := by unfold C; positivity
  have hε : 0≤2*(N:ℝ)^(-η) := by positivity
  have hCh := bflRole_outer_chart_valid M hM w s hs hw h hm y hy hY
  have hB : ∀ u∈bflOuterRolePool a b z.graph,
      |(bflOuterRootedCopies s y N (bflOuterRoleAnchors y a b u) z.graph:ℝ)-C|≤2*(N:ℝ)^(-η)*C := by
    intro u hu
    have hIn := bflRole_outer_pool_injective a b hab z.graph y s.last hCh.two hCh.before u hu
    by_contra! H
    apply hOuter
    refine ⟨w,y,s,bflOuterRoleAnchors y a b u,hCh,hIn,hi,?_⟩
    change _ ≤ |(bflOuterRootedCopies s y N (bflOuterRoleAnchors y a b u) z.graph:ℝ)-
      (N:ℝ)^(bflOuterFree s.last y).card*(((N.choose 2:ℝ)-3*((min z.index (actualCut cutoff N):ℕ):ℝ))/
        (N.choose 2:ℝ))^(bflOuterEdges s y).card|
    rw [min_eq_left hi]
    exact H.le
  have H := bflRole_outer_terminal_relative M hM w s hs hw h hm y hy hY a b z.graph T hG hnd
    hMass r C (2*(N:ℝ)^(-η)) hr hC hε hη hrow hB
  dsimp only at H ⊢
  simpa only [show (2:ℝ)*(2*(N:ℝ)^(-η))=4*(N:ℝ)^(-η) by ring] using H


set_option maxHeartbeats 5000000 in
theorem bflRole_actual_fan_terminal_portable
    {N M : ℕ} {cutoff : ℝ} (hM : 3≤M) (ζ : ℕ→ℝ) (z : TrackingState)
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
    (hi : z.index≤actualCut cutoff N) (hSide : ¬portableBFLSideBad cutoff M N η z) :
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
      (fun R hR => (portableBFL_exceptionalSide_box z u v t hUL hv hRun ht R hR hi hSide).le)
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
        have H := portableBFL_regularSide_box z (u++[c]) s t b₀ hUL hRun hn hb hO htRun ht R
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


set_option maxHeartbeats 4500000 in
theorem bflRole_physical_all_extensions_mean_nonpos_portable
    {N M : ℕ} {cutoff : ℝ} (hM : 3≤M) (a b : Fin N) (hab : a≠b) (T : Finset Offer) (z : TrackingState)
    (hT : ∀ u,u∈T ↔ faceVerts u⊆Finset.range N) (hg : ∀ e∈z.graph,e.1<e.2 ∧ e.2<N)
    (hnd : z.graph.Nodup) (hQ : (liveProposals T z.graph).Nonempty)
    (u : List LadderLetter) (c : LadderLetter) (s t : LadderState) (hs : LadderGood s) (ht : LadderGood t)
    (hrun : ladderRun emptyLadder u=some s) (hc : ladderStep s c=some t)
    (hW : BFLBoundedWord M (u++[c]))
    (γ sign r η ηO ηS K R : ℝ) (hsign : |sign|=1) (hr : 0≤r)
    (hp : 0<sharedBFLp N z.index) (hζ : 0<sharedBFLζ N M γ z.index)
    (h0 : 0<(N.choose 2:ℝ)) (hm : 3<bflStripMass (N.choose 2:ℝ) z.index)
    (hMass : (z.graph.toFinset.card:ℝ)=bflStripMass (N.choose 2:ℝ) z.index)
    (hPool : degree z.graph a.val+degree z.graph b.val<z.graph.toFinset.card)
    (hi : z.index≤actualCut cutoff N) (hOuter : ¬portableOuterFamilyBad cutoff M N ηO z)
    (hSide : ¬portableBFLSideBad cutoff M N ηS z) (hOuterSmall : 2*(N:ℝ)^(-ηO)≤1/2)
    (hη : 0≤η) (hη₁ : η≤1)
    (dLo dHi cLo cHi J : ℕ) (hJ : t.last+1≤J)
    (H : BFLForwardHostBounds (N:=N) z.graph dLo dHi cLo cHi)
    (hLd : (1-η)*((N:ℝ)*sharedBFLp N z.index)≤((dLo-J:ℕ):ℝ))
    (hLc : (1-η)*sharedBFLD N z.index≤((cLo-J:ℕ):ℝ))
    (hUd : (dHi:ℝ)≤(1+η)*((N:ℝ)*sharedBFLp N z.index))
    (hUc : (cHi:ℝ)≤(1+η)*sharedBFLD N z.index)
    (hWidth : ∀ l,BFLBoundedWord M l→sharedBFLζ N M γ z.index*(l.length:ℝ)*(3:ℝ)^(3*M)≤1/512)
    (hGood : ∀ j∈bflStripCatalogue N M,bflPhysicalStripScore N M (sharedBFLp N) (sharedBFLζ N M γ) j z<1)
    (hRows : ∀ ed∈z.graph,((trackingWedges T z.graph ed).card:ℝ)≤K) :
    let m₀ := (N.choose 2:ℝ)
    let p := sharedBFLp N z.index
    let ω := bflSignedWeight M (u++[c]).length (escapeCount (u++[c]))
    let U := t.edges\s.edges
    let Q := ((liveProposals T z.graph).card:ℝ)
    let B := bflStripBarrier N M γ m₀ ω t z.index
    let rate := bflStripRate m₀ z.index
    let κ := rate*Q
    let q := bflStripRelativeCount N m₀ c z.index
    let S := bflTemplateScale N p t
    let W := (bflRootedCopies t ht.1 N a b z.graph:ℝ)
    let V := (bflRootedCopies s hs.1 N a b z.graph:ℝ)
    let C := ((t.last+1:ℝ)+|κ-sharedBFLD N z.index|)*W
    sharedBFLD N z.index≤(257/256:ℝ)*κ →
    (∀ ed∈z.graph,|((trackingWedges T z.graph ed).card:ℝ)-κ|≤r) →
    20*r*η*S+C≤R →
    2*r*(N:ℝ)^(-ηS)*S+C≤R →
    W*r*(4*(N:ℝ)^(-ηO)+
      ((degree z.graph a.val+degree z.graph b.val:ℕ):ℝ)/(bflOuterRoleEdges a b z.graph).card)≤R →
    ((t.edges.card:ℝ)*R/Q+
      (q*V)*((U.card.choose 2:ℝ)*rate^2+(U.card:ℝ)*(s.edges.card:ℝ)*rate*K/Q)+
      (W*(t.edges.card.choose 2:ℝ)+(q*V)*(s.edges.card.choose 2:ℝ))/Q≤rate*B/64) →
    (1-1/(4*(t.edges.card:ℝ)))*ω≤sign*bflNoiseScore t s ht hs a b M γ m₀ z →
    sign*bflNoiseScore t s ht hs a b M γ m₀ z≤ω →
    (∑ j∈ordinaryChoices T z.graph ∅,
      (sign*bflNoiseScore t s ht hs a b M γ m₀ (trackingNext T ∅ z j)-
        sign*bflNoiseScore t s ht hs a b M γ m₀ z))/((ordinaryChoices T z.graph ∅).card:ℝ)≤0 := by
  dsimp only
  intro hκ hLive hR hRS hRO hRB hLo hUp
  let m₀ := (N.choose 2:ℝ)
  let p := sharedBFLp N
  let ζ := sharedBFLζ N M γ
  let ω := bflSignedWeight M (u++[c]).length (escapeCount (u++[c]))
  let Q := ((liveProposals T z.graph).card:ℝ)
  let κ := bflStripRate m₀ z.index*Q
  let q := bflStripRelativeCount N m₀ c z.index
  let W := (bflRootedCopies t ht.1 N a b z.graph:ℝ)
  let V := (bflRootedCopies s hs.1 N a b z.graph:ℝ)
  let S := bflTemplateScale N (p z.index) t
  let B := ω*ζ z.index*S
  let E := ((t.last+1:ℝ)+|κ-sharedBFLD N z.index|)*W
  change 20*r*η*S+E≤R at hR
  change 2*r*(N:ℝ)^(-ηS)*S+E≤R at hRS
  change W*r*(4*(N:ℝ)^(-ηO)+
    ((degree z.graph a.val+degree z.graph b.val:ℕ):ℝ)/(bflOuterRoleEdges a b z.graph).card)≤R at hRO
  have hN : 0<(N:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt a.isLt
  have hS : 0<S := bflTemplateScale_pos _ _ hN hp _
  have hω : 0<ω := by unfold ω bflSignedWeight; positivity
  have hκ₀ : 0≤κ := by unfold κ Q bflStripRate; exact mul_nonneg (div_nonneg (by norm_num) (le_trans (by norm_num) hm.le)) (Nat.cast_nonneg _)
  have hRpos : 0≤20*r*η*S := by positivity
  have hRE : E≤R := by linarith only [hR,hRpos]
  have hE : 0≤E := by unfold E W; positivity
  have hR' : 20*r*η*S≤R := by linarith only [hR,hE]
  have hRF : 8*r*η*S+E≤R := by
    have h : 0≤r*η*S := by positivity
    linarith only [h,hR]
  have hκ₁ : sharedBFLD N z.index≤(1+(1/64:ℝ))*κ :=
    hκ.trans (mul_le_mul_of_nonneg_right (by norm_num) hκ₀)
  have hS' : 0<ζ z.index*S := mul_pos hζ hS
  have hC := bflRole_terminal_edge_count s t hs c hc
  have hEdge : 1≤(t.edges.card:ℝ) := by
    exact_mod_cast hC.2.1.trans (Finset.card_le_card (Finset.sdiff_subset : t.edges\s.edges⊆t.edges))
  have hInv : 1/(4*(t.edges.card:ℝ))≤1 := (div_le_one (by positivity)).mpr (by linarith only [hEdge])
  have hSL : 0≤sign*bflNoiseScore t s ht hs a b M γ m₀ z :=
    (mul_nonneg (sub_nonneg.mpr hInv) hω.le).trans hLo
  have hScore := bflRole_noiseScore_as_centered s t hs ht c hc a b M γ m₀ z hp
  have hSign : 0≤sign*(W-q*V) := by
    rw [hScore,←mul_div_assoc] at hSL
    exact (div_nonneg_iff.mp hSL).elim And.left (fun H' => (not_le_of_gt hS' H'.2).elim)
  have hTop : ladderRun emptyLadder (u++[c])=some t := by rw [ladderRun_append,hrun]; simp [ladderRun,hc]
  have hPrev : BFLBoundedWord M u := BFLBoundedWord_prefix M hM u [c] hW
  have hCount := bflRole_actual_count_ratios_before_exit hM p ζ z a b hab u hPrev hp hζ (hWidth _ hPrev) hGood
  simp only [bflPhysicalWordCount,bflPhysicalWordScale,bflWordState_of_actual _ _ hrun] at hCount
  have hSp : 0≤bflTemplateScale N (p z.index) s := by unfold bflTemplateScale; positivity
  have hCount' : V≤2*bflTemplateScale N (p z.index) s := by
    unfold V
    linarith only [hCount.2.1,hSp]
  have hSJ : s.last+2≤J := by rw [(ladderStep_good_count _ _ _ hs hc).2.1] at hJ; omega
  have hShared := bflRole_all_inherited_quantitative s t hs ht c hc a b z.graph T dLo dHi cLo cHi J
    hSJ H (p z.index) η κ r hp.le hη hη₁ hr hLd hLc hUd hUc hLive hCount'
  apply bflRole_actual_signed_mean_from_local s t hs ht c hc a b M γ m₀ ω sign K R T z
    h0 hm hω hsign hnd hQ hRows hLo hUp ?_ ?_ hRB
  · dsimp only at hShared ⊢
    exact fun ed hEd => (hShared ed hEd).trans hR'
  · dsimp only
    intro e he
    have hE' := bflRole_new_edge_terminal s t c hc e he
    have he' : (e.1,t.last)∈t.edges := by
      rw [←hE']
      exact (Finset.mem_sdiff.mp he).1
    have heq : e=(e.1,t.last) := Prod.ext rfl hE'
    rw [heq]
    have hReord : -(1+(1/64:ℝ))*bflStripRate m₀ z.index*bflStripBarrier N M γ m₀ ω t z.index*Q/3=
        -(1+(1/64:ℝ))*κ*B/3 := by
      change -(1+(1/64:ℝ))*bflStripRate m₀ z.index*B*Q/3=-(1+(1/64:ℝ))*κ*B/3
      unfold κ
      ring
    rw [hReord]
    apply bflRole_terminal_before_exit_dispatch hM p ζ z a b hab T hT (fun e he => (hg e he).1)
      (u++[c]) t ht hW hTop κ sign R hsign hp hζ hκ₁ hGood hRE
    · intro y hy hMax hNo
      have hf := bflRole_outer_terminal_actual_portable hM (u++[c]) t ht hW hTop hMax y hy hNo
        a b hab z T hg hnd hPool r ηO hr hp hOuterSmall hi hOuter (by
          intro ed hEd
          rw [hMass]
          simpa only [κ,bflStripRate,div_mul_eq_mul_div, mul_comm Q] using hLive ed (List.mem_toFinset.mp hEd))
      dsimp only at hf ⊢
      rw [hMass] at hf
      have hRate' : 3*Q/bflStripMass m₀ z.index=κ := by unfold κ bflStripRate; ring
      change |bflRoleNumerator t ht.1 N a b T z.graph (y,t.last)-3*Q/bflStripMass m₀ z.index*W|≤_ at hf
      rw [hRate'] at hf
      refine ⟨0,by simpa only [sub_zero] using hf.trans hRO,?_⟩
      rw [mul_zero]
      have hB : 0≤κ*B := mul_nonneg hκ₀ (by unfold B; positivity)
      change -(1+(1/64:ℝ))*κ*B/3≤0
      nlinarith only [hB]
    · intro y f hy hFn hY hLast
      have hf := bflRole_actual_far_terminal hM p ζ z a b hab T hT
        (fun e he => (hg e he).1) u f c s t hs ht hrun hc hW hFn dLo dHi cLo cHi J hJ H
        κ r η sign hp hζ hη hη₁ hr hκ₀ hLd hLc hUd hUc hLive hWidth hGood hSign
      dsimp only at hf ⊢
      rw [hY] at hf
      obtain ⟨F,ha,hb⟩ := hf
      exact ⟨F,ha.trans hRF,hb⟩
    · intro y f hy hf hY hFan hCount hMax hNo
      have hNo' : (u++[c])[f.length-1]?≠some .escape := by simpa only [hY] using hNo
      have Hf := bflRole_actual_fan_terminal_portable hM ζ z a b hab T hT
        (fun e he => (hg e he).1) (u++[c]) f t ht hW hTop hf hFan hMax hNo'
        κ r ηS sign hsign hp hζ hr hκ hWidth hGood hLive hi hSide
      dsimp only at Hf ⊢
      rw [←hY] at Hf
      obtain ⟨F,ha,hb⟩ := Hf
      exact ⟨F,ha.trans hRS,hb⟩
    · exact he'


set_option maxHeartbeats 7400000 in
theorem bflRole_actual_drift_from_small_scalars_portable
    {N M : ℕ} {cutoff : ℝ} (hM : 3≤M) (hN : 32≤N) (a b : Fin N) (hab : a≠b)
    (T : Finset Offer) (z : TrackingState)
    (hT : ∀ u,u∈T ↔ faceVerts u⊆Finset.range N) (hg : ∀ e∈z.graph,e.1<e.2 ∧ e.2<N)
    (hnd : z.graph.Nodup) (hQ : (liveProposals T z.graph).Nonempty)
    (u : List LadderLetter) (c : LadderLetter) (s t : LadderState) (hs : LadderGood s) (ht : LadderGood t)
    (hrun : ladderRun emptyLadder u=some s) (hc : ladderStep s c=some t)
    (hW : BFLBoundedWord M (u++[c]))
    (γ sign r η ηO ηS eps : ℝ) (hsign : |sign|=1) (hr : 0≤r)
    (hp : 0<sharedBFLp N z.index) (hζ : 0<sharedBFLζ N M γ z.index)
    (hm : 3<bflStripMass (N.choose 2:ℝ) z.index)
    (hMass : (z.graph.toFinset.card:ℝ)=bflStripMass (N.choose 2:ℝ) z.index)
    (hMassLower : (N:ℝ)^2*sharedBFLp N z.index/4≤(z.graph.toFinset.card:ℝ))
    (hi : z.index≤actualCut cutoff N) (hOuter : ¬portableOuterFamilyBad cutoff M N ηO z)
    (hSide : ¬portableBFLSideBad cutoff M N ηS z) (hOuterSmall : 2*(N:ℝ)^(-ηO)≤1/2)
    (hη : 0≤eps) (hη₁ : η≤1) (hηε : eps≤η)
    (hPair : bflSignedWeight M 1 0 * sharedBFLζ N M γ z.index≤eps)
    (hDegrees : ∀ u : Fin N, |(degree z.graph u.val:ℝ)-(N:ℝ)*sharedBFLp N z.index|
       ≤eps*((N:ℝ)*sharedBFLp N z.index))
    (hP1 : ((6*M+2:ℕ):ℝ)+1≤(η-eps)*((N:ℝ)*sharedBFLp N z.index))
    (hP2 : ((6*M+2:ℕ):ℝ)+1≤(η-eps)*sharedBFLD N z.index)
    (hWidth : ∀ l,BFLBoundedWord M l→sharedBFLζ N M γ z.index*(l.length:ℝ)*(3:ℝ)^(3*M)≤1/512)
    (hGood : ∀ j∈bflStripCatalogue N M,bflPhysicalStripScore N M (sharedBFLp N) (sharedBFLζ N M γ) j z<1) :
    let L := ((6*M+2:ℕ):ℝ)
    let m₀ := (N.choose 2:ℝ)
    let ζ := sharedBFLζ N M γ z.index
    let ω := bflSignedWeight M (u++[c]).length (escapeCount (u++[c]))
    let Q := ((liveProposals T z.graph).card:ℝ)
    let rate := bflStripRate m₀ z.index
    let κ := rate*Q
    let D := sharedBFLD N z.index
    D≤(257/256:ℝ)*κ →
    (∀ ed∈z.graph,|((trackingWedges T z.graph ed).card:ℝ)-κ|≤r) →
    r≤κ →
    r*η≤κ*ζ/(16384*L) →
    r*(N:ℝ)^(-ηS)≤κ*ζ/(16384*L) →
    r*(4*(N:ℝ)^(-ηO)+32/(N:ℝ))≤κ*ζ/(16384*L) →
    L+|κ-D|≤κ*ζ/(16384*L) →
    rate/ζ≤1/(8192*L^2) →
    1/(κ*ζ)≤1/(8192*L^2) →
    (1-1/(4*(t.edges.card:ℝ)))*ω≤sign*bflNoiseScore t s ht hs a b M γ m₀ z →
    sign*bflNoiseScore t s ht hs a b M γ m₀ z≤ω →
    (∑ j∈ordinaryChoices T z.graph ∅,
       (sign*bflNoiseScore t s ht hs a b M γ m₀ (trackingNext T ∅ z j)-
         sign*bflNoiseScore t s ht hs a b M γ m₀ z))/((ordinaryChoices T z.graph ∅).card:ℝ)≤0 := by
  dsimp only
  intro hκ hLive hrκ hE₁ hE₂ hE₃ hE₄ hRate hKζ hLo hUp
  let J := 6*M+2
  let L : ℝ := J
  let m₀ := (N.choose 2:ℝ)
  let p := sharedBFLp N
  let A := sharedBFLζ N M γ
  let ζ := A z.index
  let ω := bflSignedWeight M (u++[c]).length (escapeCount (u++[c]))
  let Q := ((liveProposals T z.graph).card:ℝ)
  let rate := bflStripRate m₀ z.index
  let κ := rate*Q
  let q := bflStripRelativeCount N m₀ c z.index
  let D := sharedBFLD N z.index
  let S := bflTemplateScale N (p z.index) t
  let S₀ := bflTemplateScale N (p z.index) s
  let W := (bflRootedCopies t ht.1 N a b z.graph:ℝ)
  let V := (bflRootedCopies s hs.1 N a b z.graph:ℝ)
  let K := 2*κ
  let R := κ*ζ*S/(128*L)
  have hL : 0<L := by unfold L J; positivity
  have hN0 : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hm₀ : 0<m₀ := by unfold m₀; exact_mod_cast Nat.choose_pos (show 2≤N by omega)
  have hQ0 : 0<Q := by unfold Q; exact_mod_cast (Finset.card_pos.mpr hQ)
  have hr0 : 0<rate := by unfold rate bflStripRate; exact div_pos (by norm_num) (by linarith only [hm])
  have hκ0 : 0<κ := mul_pos hr0 hQ0
  have hRows : ∀ ed∈z.graph,((trackingWedges T z.graph ed).card:ℝ)≤K := by
    intro ed he
    have H := (abs_le.mp (hLive ed he)).2
    change _-κ≤r at H
    change r≤κ at hrκ
    unfold K
    linarith only [H,hrκ]
  have hη0 : 0≤η := hη.trans hηε
  have heps : eps≤1 := hηε.trans hη₁
  have hD0 : 0≤D := by unfold D sharedBFLD; positivity
  have hDeg0 : 0≤(N:ℝ)*p z.index := by positivity
  have hPairs : ∀ v w : Fin N,v≠w→
      |((allPairWedges T z.graph (canonicalEdge v.val w.val)).card:ℝ)-D|≤eps*D := by
    intro v w hne
    have H := bflRole_actual_pairs_before_exit hM p A z v w hne T hT
      (fun ed h => (hg ed h).1) hp hζ hGood
    exact H.trans (mul_le_mul_of_nonneg_right hPair hD0)
  obtain ⟨dl,du,cl,cu,hHost,hLd,hLc,hUd,hUc⟩ :=
    bflRole_true_host_rounding z.graph hnd hg T hT ((N:ℝ)*p z.index) D eps η J
      hDeg0 hD0 hη heps hηε hP1 hP2 hDegrees hPairs
  have hDeg2 (v : Fin N) : (degree z.graph v.val:ℝ)≤2*(N:ℝ)*p z.index := by
    have h := (abs_le.mp (hDegrees v)).2
    have H := mul_le_mul_of_nonneg_right heps hDeg0
    linarith only [h,H]
  obtain ⟨hPool,hFrac⟩ := bflRole_outer_pool_fraction a b z.graph hnd (p z.index) hp hN
    hMassLower (hDeg2 a) (hDeg2 b)
  have hTop : ladderRun emptyLadder (u++[c])=some t := by rw [ladderRun_append,hrun]; simp [ladderRun,hc]
  have hPrev : BFLBoundedWord M u := BFLBoundedWord_prefix M hM u [c] hW
  have hTLen := (ladder_count_exponents t (u++[c]) hTop).1
  have hWLen := BFLBoundedWord_length_le M hM hW
  have htJ : t.last+1≤J := by unfold J; omega
  have hS : 0<S := bflTemplateScale_pos _ _ hN0 hp _
  have hS₀ : 0<S₀ := bflTemplateScale_pos _ _ hN0 hp _
  have hq : 0≤q := by
    change 0 ≤ (N : ℝ) * (p z.index)^c.edgeCount
    exact mul_nonneg hN0.le (pow_nonneg hp.le _)
  have hSc : S=q*S₀ := bflTemplateScale_step N (p z.index) s t c hs hc
  have hWt := bflRole_actual_count_ratios_before_exit hM p A z a b hab (u++[c]) hW hp hζ (hWidth _ hW) hGood
  have hVt := bflRole_actual_count_ratios_before_exit hM p A z a b hab u hPrev hp hζ (hWidth _ hPrev) hGood
  simp only [bflPhysicalWordCount,bflPhysicalWordScale,bflWordState_of_actual _ _ hTop] at hWt
  simp only [bflPhysicalWordCount,bflPhysicalWordScale,bflWordState_of_actual _ _ hrun] at hVt
  change 0<W ∧ W≤(257/256:ℝ)*S ∧ _ at hWt
  change 0<V ∧ V≤(257/256:ℝ)*S₀ ∧ _ at hVt
  have hW₂ : W≤2*S := by linarith only [hWt.2.1,hS]
  have hV₂ : q*V≤2*S := by
    have H := mul_le_mul_of_nonneg_left (show V≤2*S₀ from by linarith only [hVt.2.1,hS₀]) hq
    rw [hSc]
    linarith only [H]
  have hF₃ : r*(4*(N:ℝ)^(-ηO)+
      ((degree z.graph a.val+degree z.graph b.val:ℕ):ℝ)/(bflOuterRoleEdges a b z.graph).card)
        ≤κ*ζ/(16384*L) :=
    (mul_le_mul_of_nonneg_left (add_le_add_right hFrac _) hr).trans hE₃
  have hC' : (t.last+1:ℝ)+|κ-D|≤κ*ζ/(16384*L) := by
    have h : (t.last+1:ℝ)≤L := by unfold L; exact_mod_cast htJ
    exact (add_le_add_left h _).trans hE₄
  have hNum := bflRole_local_error_small L κ ζ S W r η ((N:ℝ)^(-ηS)) ((N:ℝ)^(-ηO))
    (((degree z.graph a.val+degree z.graph b.val:ℕ):ℝ)/(bflOuterRoleEdges a b z.graph).card)
    ((t.last+1:ℝ)+|κ-D|) hL hκ0.le hζ.le hS.le hW₂ hr (by positivity) (by positivity)
    (by positivity) hE₁ hE₂ hF₃ hC'
  have hω : 1≤ω := by unfold ω bflSignedWeight; exact one_le_pow₀ (by norm_num)
  have hCurv := bflRole_curvature_error_small L rate K Q ζ κ ω hL hr0 hQ0 hζ hω rfl le_rfl hRate hKζ
  have hRf : L*R/Q≤rate*(ω*ζ*S)/128 := by
    have H : L*R/Q=rate*(ζ*S)/128 := by unfold R κ; field_simp [hL.ne',hQ0.ne']
    rw [H]
    have HR := mul_le_mul_of_nonneg_right hω (show 0≤rate*ζ*S/128 by positivity)
    nlinarith only [HR]
  let U := t.edges\s.edges
  have hTcard := (ladder_count_exponents t (u++[c]) hTop).2
  have hKcard : t.edges.card≤J := by unfold J; omega
  have hScard : s.edges.card≤J :=
    (Finset.card_le_card (ladderRun_edges_mono s t [c] (by simp [ladderRun,hc]))).trans hKcard
  have hUcard : U.card≤J := (Finset.card_le_card (Finset.sdiff_subset : t.edges\s.edges⊆t.edges)).trans hKcard
  have hCh (n : ℕ) (hn : n≤J) : (n.choose 2:ℝ)≤L^2 := by
    have H := Nat.choose_le_pow_div (α:=ℝ) 2 n
    norm_num at H
    have H' : (n:ℝ)≤L := by unfold L; exact_mod_cast hn
    have H'' := pow_le_pow_left₀ (Nat.cast_nonneg n : (0:ℝ)≤n) H' 2
    nlinarith only [H,H'',sq_nonneg (n:ℝ)]
  have hUP : (U.card:ℝ)*(s.edges.card:ℝ)≤L^2 := by
    rw [pow_two]
    apply mul_le_mul (by unfold L; exact_mod_cast hUcard) (by unfold L; exact_mod_cast hScard)
      (Nat.cast_nonneg _) hL.le
  have hRB := bflRole_ledger_error_envelope L t.edges.card (U.card.choose 2) (t.edges.card.choose 2)
    (s.edges.card.choose 2) U.card s.edges.card W (q*V) S (ω*ζ) rate K Q R
    (by unfold L; exact_mod_cast hKcard) (by unfold R; positivity)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (hCh _ hUcard) (hCh _ hKcard) (hCh _ hScard) hUP hW₂ hV₂ hS.le hQ0 hr0.le
    (by unfold K; positivity) hRf hCurv
  exact bflRole_physical_all_extensions_mean_nonpos_portable hM a b hab T z hT hg hnd hQ
    u c s t hs ht hrun hc hW γ sign r η ηO ηS K R hsign hr hp hζ hm₀ hm hMass hPool
    hi hOuter hSide hOuterSmall hη0 hη₁ dl du cl cu J htJ hHost hLd hLc hUd hUc hWidth hGood hRows
    hκ hLive hNum.1 hNum.2.1 hNum.2.2 hRB hLo hUp


set_option maxHeartbeats 7800000 in
theorem bflRole_physical_drift_from_cutoff_guards_portable
    {N M : ℕ} {cutoff : ℝ} (hM : 3≤M) (hN : 32≤N)
    (hc0 : 0≤cutoff) (hc1 : cutoff≤1/2) (hMcut : 1/(M:ℝ)≤cutoff) {γ qa ηO ηD ηS ε : ℝ} (ha : 0<qa)
    (hnumeric : BFLRoleAsymKnobs N M γ qa ηO ηD ηS)
    (z : TrackingState) (hBefore : portableBFLBeforeStrips cutoff N M γ z.index z.graph)
    (hAux : ¬portableBFLAllAuxBad cutoff N M γ qa ηO ηD ηS ε z)
    (a b : Fin N) (hab : a≠b)
    (u : List LadderLetter) (c : LadderLetter) (s t : LadderState) (hs : LadderGood s) (ht : LadderGood t)
    (hrun : ladderRun emptyLadder u=some s) (hc : ladderStep s c=some t)
    (hW : BFLBoundedWord M (u++[c])) (sign : ℝ) (hsign : |sign|=1) :
    let T := physicalCompleteOffers N
    let m₀ := (N.choose 2:ℝ)
    let ω := bflSignedWeight M (u++[c]).length (escapeCount (u++[c]))
    (1-1/(4*(t.edges.card:ℝ)))*ω≤sign*bflNoiseScore t s ht hs a b M γ m₀ z →
    sign*bflNoiseScore t s ht hs a b M γ m₀ z≤ω →
    (ordinaryChoices T z.graph ∅).Nonempty →
    (∑ j∈ordinaryChoices T z.graph ∅,
       (sign*bflNoiseScore t s ht hs a b M γ m₀ (trackingNext T ∅ z j)-
         sign*bflNoiseScore t s ht hs a b M γ m₀ z))/((ordinaryChoices T z.graph ∅).card:ℝ)≤0 := by
  dsimp only
  intro hLo hUp hNon
  let T := physicalCompleteOffers N
  let x : ℝ := N
  let p := sharedBFLp N z.index
  let ζ := sharedBFLζ N M γ z.index
  let D := sharedBFLD N z.index
  let m₀ := (N.choose 2:ℝ)
  let m := bflStripMass m₀ z.index
  let C₀ := bflSignedWeight M 1 0
  let C := bflRoleRowC M
  let L : ℝ := ((6*M+2:ℕ):ℝ)
  let α := x^(-qa)
  let E := bflRoleHostEps N M γ ηD
  let η := 2*E
  let Q := ((liveProposals T z.graph).card:ℝ)
  let rate := 3/m
  let κ := rate*Q
  let r := C*(κ*ζ)
  have hi : z.index≤actualCut cutoff N := hBefore.1
  have hscl := portableBFL_physical_scalar_at (by omega : 16≤N) hi hc0 hc1 hMcut γ
  have hp : 0<p := hscl.pPos
  have hζ : 0<ζ := hscl.ζPos
  have hζU : ζ≤x^(-γ) := hscl.ζUpper
  have hm : 3<m := hscl.massThree
  have hx1 : 1≤x := by unfold x; exact_mod_cast (show 1≤N by omega)
  have hx : 0<x := by linarith only [hx1]
  have hD : 0<D := by unfold D sharedBFLD; positivity
  have hC₀ : 0<C₀ := by unfold C₀ bflSignedWeight; positivity
  have hC : 0<C := by unfold C bflRoleRowC bflSignedWeight; positivity
  have hL : 0<L := by unfold L; positivity
  have hα : 0<α := by unfold α; positivity
  have hα1 : α≤1 := by unfold α; exact Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith only [ha])
  have hLive := portableBFL_state_live (by omega : 12≤N) hM hc0 hc1 hMcut hBefore
  obtain ⟨hnd,hMass,_ ,hg,hRows⟩ := hLive
  have hQb : ¬portableBFLQBad cutoff N M γ qa z := fun H => hAux (Or.inl (Or.inl H))
  have hOb : ¬portableOuterFamilyBad cutoff M N ηO z := fun H => hAux (Or.inl (Or.inr H))
  have hDb : ¬portableBFLDegreeBad cutoff N ηD z := fun H => hAux (Or.inr (Or.inl H))
  have hSb : ¬portableBFLSideBad cutoff M N ηS z := fun H => hAux (Or.inr (Or.inr (Or.inl H)))
  have hQclose : |κ-D|≤2*α*ζ*D := by
    apply le_of_lt
    apply lt_of_not_ge
    intro H
    apply hQb
    refine ⟨hi,?_⟩
    change 2*(α*ζ)*D≤|3*Q/m-D|
    have h : 3*Q/m=κ := by unfold κ rate; ring
    rw [h,←mul_assoc]
    exact H
  have hAζ : 2*α*ζ≤1/512 :=
    (mul_le_mul_of_nonneg_left hζU (by positivity : 0≤2*α)).trans hnumeric.calibration
  obtain ⟨hκR,hκ2,hκGap,hRK⟩ :=
    bflRole_triangle_and_row_calibration D κ ζ α C₀ hD hζ hα.le hα1 hC₀.le hAζ hQclose
  have hκ : 0<κ := (by positivity : 0<D/2).trans_le hκ2
  have hr : 0≤r := by unfold r; positivity
  have hRows' : ∀ ed∈z.graph,|((trackingWedges T z.graph ed).card:ℝ)-κ|≤r :=
    fun e he => hRK _ (hRows e he)
  have hCζ : C*ζ≤1 := (mul_le_mul_of_nonneg_left hζU hC.le).trans hnumeric.cζ
  have hrκ : r≤κ := by
    unfold r
    have h := mul_le_mul_of_nonneg_right hCζ hκ.le
    nlinarith only [h]
  have hE0 : 0≤E := by unfold E bflRoleHostEps bflSignedWeight; positivity
  have hηE : E≤η := by unfold η; linarith only [hE0]
  have hPair : C₀*ζ≤E := by
    have h := mul_le_mul_of_nonneg_left hζU hC₀.le
    have H : 0≤2*x^(-ηD) := by positivity
    change _≤2*x^(-ηD)+C₀*x^(-γ)
    linarith only [h,H]
  have hDeg (v : Fin N) : |(degree z.graph v.val:ℝ)-(N:ℝ)*p|
      ≤E*((N:ℝ)*p) := by
    have H : |(degree z.graph v.val:ℝ)-(N:ℝ)*p|≤2*x^(-ηD)*((N:ℝ)*p) := by
      refine le_of_lt (lt_of_not_ge ?_)
      intro h
      exact hDb ⟨v.val,Finset.mem_range.mpr v.isLt,hi,h⟩
    apply H.trans
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    change 2*x^(-ηD)≤2*x^(-ηD)+C₀*x^(-γ)
    exact le_add_of_nonneg_right (by positivity)
  have hDpos : x^(2/(M:ℝ))≤D := hscl.DLower
  have hPD : D≤x*p := by
    change x*p^2≤x*p
    have hp₂ : p^2≤p := by nlinarith only [mul_le_mul_of_nonneg_left hscl.pOne hp.le]
    exact mul_le_mul_of_nonneg_left hp₂ hx.le
  have hRound : L+1≤x^(2/(M:ℝ)-ηD) := by
    have H : 1/x^(2/(M:ℝ)-ηD)≤1/(L+1) := by
      rw [one_div,←Real.rpow_neg hx.le]
      exact hnumeric.hostRound
    exact (one_div_le_one_div (by positivity) (by positivity)).mp H
  have hRound' : L+1≤(η-E)*D := by
    have hE : x^(-ηD)≤η-E := by
      unfold η E bflRoleHostEps
      have H : 0≤C₀*x^(-γ) := by positivity
      have H' : 0≤x^(-ηD) := by positivity
      nlinarith only [H,H']
    have H : x^(2/(M:ℝ)-ηD)=x^(-ηD)*x^(2/(M:ℝ)) := by
      rw [←Real.rpow_add hx]
      congr 1
      ring
    rw [H] at hRound
    exact hRound.trans (mul_le_mul hE hDpos (by positivity) (sub_nonneg.mpr hηE))
  have hPdeg : L+1≤(η-E)*(x*p) :=
    hRound'.trans (mul_le_mul_of_nonneg_left hPD (sub_nonneg.mpr hηE))
  have hWidth (l : List LadderLetter) (hLw : BFLBoundedWord M l) :
      ζ*(l.length:ℝ)*(3:ℝ)^(3*M)≤1/512 := by
    have hL' : (l.length:ℝ)≤3*M := by
      have H := BFLBoundedWord_length_le M hM hLw
      have H' : l.length≤3*M := by omega
      exact_mod_cast H'
    refine (mul_le_mul_of_nonneg_right ?_ (by positivity : 0≤(3:ℝ)^(3*M))).trans hnumeric.widths
    exact mul_le_mul hζU hL' (Nat.cast_nonneg _) (by positivity)
  have hInv : 1/(κ*ζ)≤2*x^(-(2/(M:ℝ)-γ)) := by
    have HL : x^(2/(M:ℝ)-γ)/2≤κ*ζ := by
      have H := mul_le_mul_of_nonneg_right hκ2 hζ.le
      have hd := hscl.DζLower
      change x^(2/(M:ℝ)-γ)≤D*ζ at hd
      linarith only [H,hd]
    have Heq : 1/(x^(2/(M:ℝ)-γ)/2)=2*x^(-(2/(M:ℝ)-γ)) := by
      rw [Real.rpow_neg hx.le]
      field_simp [(Real.rpow_pos_of_pos hx (2/(M:ℝ)-γ)).ne']
    rw [←Heq]
    exact one_div_le_one_div_of_le (by positivity) HL
  have hScoll : 1/(κ*ζ)≤1/(32768*L^2) := hInv.trans hnumeric.collision
  have hCollision : L≤κ*ζ/(32768*L) := by
    have hX := (one_div_le_one_div (by positivity : 0<κ*ζ) (by positivity : 0<32768*L^2)).mp hScoll
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith only [hX]
  have hTri : |κ-D|≤κ*ζ/(32768*L) := by
    refine hκGap.trans ?_
    have H := mul_le_mul_of_nonneg_right hnumeric.triang (mul_nonneg hκ.le hζ.le)
    change 4*α*(κ*ζ)≤_
    convert H using 1; ring
  have hNum : L+|κ-D|≤κ*ζ/(16384*L) := by
    have H := add_le_add hCollision hTri
    convert H using 1; ring
  have hML : (N:ℝ)^2*p/4≤(z.graph.toFinset.card:ℝ) := hscl.massLower.trans hMass.ge
  have hNon' : (liveProposals T z.graph).Nonempty := by
    simpa [ordinaryChoices,liveProposals,touches] using hNon
  have Local (ρ : ℝ) (hρ : C*ρ≤1/(16384*L)) : r*ρ≤κ*ζ/(16384*L) := by
    have H := mul_le_mul_of_nonneg_right hρ (mul_nonneg hκ.le hζ.le)
    unfold r
    convert H using 1 <;> ring
  have hInv' : 1/(κ*ζ)≤1/(8192*L^2) :=
    hScoll.trans (one_div_le_one_div_of_le (by positivity) (by
      have H := sq_nonneg L; linarith only [H]))
  exact bflRole_actual_drift_from_small_scalars_portable hM hN a b hab T z
    (fun _ => mem_physicalCompleteOffers) hg hnd hNon' u c s t hs ht hrun hc hW γ sign r η ηO ηS E
    hsign hr hp hζ hm hMass hML hi hOb hSb hnumeric.outer hE0 hnumeric.hosts hηE hPair hDeg
    hPdeg hRound' hWidth hBefore.2.2 hκR hRows' hrκ
    (Local η hnumeric.forward) (Local _ hnumeric.side) (Local _ hnumeric.pool)
    hNum (hscl.rateOverζ.trans hnumeric.curve) hInv' hLo hUp


#print axioms bflRole_physical_drift_from_cutoff_guards_portable
end JSP960.RemovalTerminalLaw
