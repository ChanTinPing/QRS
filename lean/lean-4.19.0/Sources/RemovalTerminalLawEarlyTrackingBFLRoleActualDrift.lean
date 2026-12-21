module

public import RemovalTerminalLawEarlyTrackingBFLRoleFarActual
public import RemovalTerminalLawEarlyTrackingBFLRoleFanActual
public import RemovalTerminalLawEarlyTrackingBFLRoleOuterActual
public import RemovalTerminalLawEarlyTrackingBFLRoleInheritedAll
public import RemovalTerminalLawEarlyTrackingBFLRoleClassDispatch
public import RemovalTerminalLawEarlyTrackingBFLRoleUniformLedger
@[expose] public section

namespace JSP960.RemovalTerminalLaw
open TerminalInvariants RemovalProcess BookPrivateCavity BookJointSurvival
open scoped BigOperators

set_option maxHeartbeats 4500000 in
theorem bflRole_physical_all_extensions_mean_nonpos
    {N M : ℕ} (hM : 3≤M) (a b : Fin N) (hab : a≠b) (T : Finset Offer) (z : TrackingState)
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
    (hi : z.index≤sharedBFLH N) (hOuter : ¬outerFamilyBad M N ηO z)
    (hSide : ¬sharedBFLSideBad M N ηS z) (hOuterSmall : 2*(N:ℝ)^(-ηO)≤1/2)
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
      have hf := bflRole_outer_terminal_actual hM (u++[c]) t ht hW hTop hMax y hy hNo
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
      have Hf := bflRole_actual_fan_terminal hM ζ z a b hab T hT
        (fun e he => (hg e he).1) (u++[c]) f t ht hW hTop hf hFan hMax hNo'
        κ r ηS sign hsign hp hζ hr hκ hWidth hGood hLive hi hSide
      dsimp only at Hf ⊢
      rw [←hY] at Hf
      obtain ⟨F,ha,hb⟩ := Hf
      exact ⟨F,ha.trans hRS,hb⟩
    · exact he'

end JSP960.RemovalTerminalLaw
