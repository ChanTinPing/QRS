module

public import BookPrivateCavityBFLSharedRows
public import BookPrivateCavityBFLForwardSideAll
@[expose] public section

namespace JSP960.BookPrivateCavity
open Filter Real Asymptotics JSP960.RemovalTerminalLaw JSP960.RemovalProcess JSP960.TerminalInvariants
open scoped Topology

set_option maxHeartbeats 1700000 in
theorem eventually_sharedBFL_sideChart_before_strips {j : ℕ} (F : ForwardSideFan j)
    (t : LadderState) (ht : LadderGood t) (I : Finset ℕ) (hI : F.RootCompatible I)
    (h0 : 0∈I) (h1 : 1∈I)
    (hCov : I ∪ (Finset.univ : Finset (Fin (j+1))).image F.label = Finset.range (t.last+1))
    (hEdges : forwardCoreTests t I=F.edges)
    (M : ℕ) (hM : 3≤M) (hSz : j+1=M-1)
    (hMcut : 1/(M:ℝ)≤1/10000000000) {γ γ' η : ℝ}
    (hΓ : γ'<γ) (hη : 0<η) (hEg : η<γ') (hEm : η<1/(2*(M:ℝ))) (q : ℝ) (hq : 0≤q) :
    ∀ᶠ N : ℕ in atTop,
      let s := physicalCompleteTrackingState N
      let T := physicalCompleteOffers N
      let H := sharedBFLH N
      let p := sharedBFLp N
      let Scale (z : TrackingState) := (N:ℝ)^(j+1)*(p z.index)^F.edges.card
      trackingHit T ∅ (fun z => ¬sharedBFLBeforeStrips N M γ z.index z.graph)
        (fun z => ∃ r : ℕ→Fin N, Set.InjOn r I ∧ z.index≤H ∧
          (N:ℝ)^(-η)*Scale z≤|((fullSideLadderRoster t ht I r z.graph).card:ℝ)-Scale z|)
        H s ≤ (N:ℝ)^(-q) := by
  let q' := q+(I.card:ℝ)
  have hq' : 0≤q'+2 := by dsimp [q']; positivity
  have HC := eventually_side_forward_real F I hI M hM hSz hη hEg hEm hq'
  have HRow := eventually_sharedBFL_uniform_rows M hM hMcut hΓ
  have HThin := eventually_side_thin_numerics M F.edges.card hM (show 0<γ' by linarith)
  filter_upwards [HC,HRow,HThin,eventually_ge_atTop (max 12 (j+1))] with
    N HCN hRowN HThinN hN
  dsimp only
  let x : ℝ := N
  let s := physicalCompleteTrackingState N
  let T := physicalCompleteOffers N
  let H := sharedBFLH N
  let p := sharedBFLp N
  let m₀ := (N.choose 2:ℝ)
  let δ := x^(-γ')
  let good := sharedBFLBeforeStrips N M γ
  let stop (z : TrackingState) : Prop := ¬good z.index z.graph
  let Scale (z : TrackingState) := x^(j+1)*(p z.index)^F.edges.card
  let P (r : ℕ→Fin N) (z : TrackingState) := z.index≤H ∧ x^(-η)*Scale z≤
    |((fullSideLadderRoster t ht I r z.graph).card:ℝ)-Scale z|
  have hN12 : 12≤N := (le_max_left ..).trans hN
  have hN1 : 1≤N := by omega
  have hx : 0<x := by
    change (0:ℝ)<(N:ℝ)
    exact_mod_cast (show 0<N by omega)
  have hxJ : ((j+1:ℕ):ℝ)≤x := by
    change ((j+1:ℕ):ℝ)≤(N:ℝ)
    exact_mod_cast (show j+1≤N from (le_max_right ..).trans hN)
  obtain ⟨hH,hLo,_,hp,_,_⟩ := sharedBFL_cutoff_numerics hN12 hMcut
  have hThin := HThinN m₀ δ H hLo (Real.rpow_nonneg hx.le _) le_rfl hp
  dsimp only at hThin
  obtain ⟨hm,hSix,hmN,hK,hD,hδcap,hδlog,hlog⟩ := hThin
  have hG := fun i G hg => hRowN i G hg
  have hExt : ∀ r r' : ℕ→Fin N, (∀ i∈I,r i=r' i) → ∀ z, P r z→P r' z := by
    intro r r' he z hz
    simpa only [P,←full_side_roster_root_congr t ht I h0 h1 r r' he z.graph] using hz
  refine trackingHit_side_root_union I ⟨0,by omega⟩ T stop P H s q hExt ?_
  intro r hr
  have hComplete : ∀ e : Edge,e.1<e.2 → e.2<N → e∈s.graph := by
    intro e h1 h2
    exact Finset.mem_toList.mpr (mem_physicalCompleteEdges.mpr ⟨h1,h2⟩)
  have hC := HCN r hr T good H s m₀ δ ((N:ℝ)/m₀^2) rfl hComplete
    hm hSix hmN hK hD (Real.rpow_nonneg hx.le _) hδcap le_rfl hδlog hlog hp (by
      intro i G hg
      obtain ⟨hNo,hMass,hNon,hLbl,hR⟩ := hG i G hg
      exact ⟨hNo,hMass,hNon,fun e he => (hLbl e he).1,hR⟩)
  refine (trackingHit_mono T ∅ stop _ _ (fun z hz => ?_) H s).trans (hC.trans ?_)
  · obtain ⟨hi,hz⟩ := hz
    refine ⟨hi,?_⟩
    have hScale : sidePhysicalScale N j F.edges.card m₀ H z.index=Scale z := by
      simp only [Scale,sidePhysicalScale,min_eq_left hi,p,sharedBFLp,bflNoiseDensity,m₀,x]
    rw [hScale,sideFull_roster_ladder_count F t ht I hI h0 h1 hCov hEdges]
    have hp0 : 0<p z.index := (Real.rpow_pos_of_pos hx _).trans_le
      (sharedBFL_density_ceil hN12 hi hMcut)
    have hPos : 0<Scale z := mul_pos (pow_pos hx _) (pow_pos hp0 _)
    have hA : |((fullSideLadderRoster t ht I r z.graph).card:ℝ)-Scale z| =
        Scale z*|((fullSideLadderRoster t ht I r z.graph).card:ℝ)/Scale z-1| := by
      have he : ((fullSideLadderRoster t ht I r z.graph).card:ℝ)-Scale z =
          Scale z*(((fullSideLadderRoster t ht I r z.graph).card:ℝ)/Scale z-1) := by
        field_simp [hPos.ne']
      rw [he,abs_mul,abs_of_pos hPos]
    rw [hA,mul_comm (x^(-η)) (Scale z)] at hz
    exact le_of_mul_le_mul_left hz hPos
  · have hH' : ((H:ℝ)+1)≤x^2 := by
      change ((H:ℝ)+1)≤(N:ℝ)^2
      exact_mod_cast hH
    have hB : ((H:ℝ)+1)*((j+1:ℕ):ℝ)*x ≤ x^4 := by
      have hA := mul_le_mul hH' hxJ (by positivity) (sq_nonneg x)
      have h := mul_le_mul_of_nonneg_right hA hx.le
      exact h
    have h2 : (2:ℝ)≤x := by
      change (2:ℝ)≤(N:ℝ)
      exact_mod_cast (show 2≤N by omega)
    have hE : x^4*x^(-(q'+2)-4)=x^(-q'-2) := by
      rw [←Real.rpow_natCast,←Real.rpow_add hx]
      congr 1
      push_cast
      ring
    change x^(-(q'+2)-1)+((H:ℝ)+1)*((j+1:ℕ):ℝ)*x*x^(-(q'+2)-4)≤x^(-q')
    refine (add_le_add_right (mul_le_mul_of_nonneg_right hB (by positivity)) _).trans ?_
    rw [hE,show -(q'+2)-1= -q'-2-1 by ring]
    have hExp : x^(-q'-2-1)≤x^(-q'-2) := Real.rpow_le_rpow_of_exponent_le
        (show 1≤x by linarith) (by linarith)
    refine (add_le_add_left hExp _).trans ?_
    rw [show -q'-2= -q'+ -2 by ring,Real.rpow_add hx,←two_mul,
      show 2*(x^(-q')*x^(-2:ℝ))=(2*x^(-2:ℝ))*x^(-q') by ring]
    refine (mul_le_mul_of_nonneg_right ?_ (by positivity)).trans_eq (one_mul _)
    rw [Real.rpow_neg hx.le,Real.rpow_two,←div_eq_mul_inv]
    exact (div_le_one (sq_pos_of_pos hx)).mpr (by nlinarith only [h2,sq_nonneg (x-1)])

end JSP960.BookPrivateCavity

