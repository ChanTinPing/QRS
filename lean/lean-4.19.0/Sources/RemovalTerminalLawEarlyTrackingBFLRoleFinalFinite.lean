module

public import RemovalTerminalLawEarlyTrackingBFLRoleActualDrift
public import RemovalTerminalLawEarlyTrackingBFLRoleOuterPoolBudget
public import RemovalTerminalLawEarlyTrackingBFLRoleTrueHostWindow
public import RemovalTerminalLawEarlyTrackingBFLRoleBudgetNumeric
public import Mathlib.Data.Nat.Choose.Bounds
@[expose] public section

namespace JSP960.RemovalTerminalLaw
open TerminalInvariants RemovalProcess BookPrivateCavity BookJointSurvival
open scoped BigOperators

set_option maxHeartbeats 7400000 in
theorem bflRole_actual_drift_from_small_scalars
    {N M : ℕ} (hM : 3≤M) (hN : 32≤N) (a b : Fin N) (hab : a≠b)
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
    (hi : z.index≤sharedBFLH N) (hOuter : ¬outerFamilyBad M N ηO z)
    (hSide : ¬sharedBFLSideBad M N ηS z) (hOuterSmall : 2*(N:ℝ)^(-ηO)≤1/2)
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
    change 0 ≤ (N:ℝ)*(p z.index)^c.edgeCount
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
  exact bflRole_physical_all_extensions_mean_nonpos hM a b hab T z hT hg hnd hQ
    u c s t hs ht hrun hc hW γ sign r η ηO ηS K R hsign hr hp hζ hm₀ hm hMass hPool
    hi hOuter hSide hOuterSmall hη0 hη₁ dl du cl cu J htJ hHost hLd hLc hUd hUc hWidth hGood hRows
    hκ hLive hNum.1 hNum.2.1 hNum.2.2 hRB hLo hUp

end JSP960.RemovalTerminalLaw
