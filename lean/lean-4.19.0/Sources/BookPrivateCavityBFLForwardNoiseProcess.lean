module

public import BookPrivateCavityBFLForwardNoiseEntrance
public import RemovalTerminalLawEarlyTrackingCritical
@[expose] public section

namespace JSP960.BookPrivateCavity
open JSP960.RemovalTerminalLaw JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookJointSurvival
open scoped BigOperators

noncomputable def bflNoiseZeta (N M : ℕ) (γ m₀ : ℝ) (i : ℕ) : ℝ :=
  (N:ℝ)^(-γ)*(N:ℝ)^(-(1/2:ℝ)+1/(M:ℝ))/bflNoiseDensity m₀ i

noncomputable def bflNoisePinRatio (N : ℕ) (m₀ ε : ℝ) (i : ℕ) : ℝ :=
  (N:ℝ)^ε/((N:ℝ)*(bflNoiseDensity m₀ i)^2)

noncomputable def bflNoiseScore {N : ℕ} (s t : LadderState) (hs : LadderGood s) (ht : LadderGood t)
    (a b : Fin N) (M : ℕ) (γ m₀ : ℝ) (z : TrackingState) : ℝ :=
  let ζ := bflNoiseZeta N M γ m₀ z.index;
  (bflRootedCopies s hs.1 N a b z.graph:ℝ)/(ζ*bflNoiseScale s N m₀ z.index) -
    (bflRootedCopies t ht.1 N a b z.graph:ℝ)/(ζ*bflNoiseScale t N m₀ z.index)

theorem bflNoiseDensity_succ (m₀ : ℝ) (i : ℕ) (h0 : 0<m₀) (hm : 0<m₀-3*(i:ℝ)) :
    bflNoiseDensity m₀ (i+1)=bflNoiseDensity m₀ i*(1-3/(m₀-3*(i:ℝ))) := by
  unfold bflNoiseDensity
  push_cast
  field_simp [h0.ne',hm.ne']
  ring

theorem bflNoiseScale_succ (s : LadderState) (N : ℕ) (m₀ : ℝ) (i : ℕ)
    (h0 : 0<m₀) (hm : 0<m₀-3*(i:ℝ)) :
    bflNoiseScale s N m₀ (i+1)=
      bflNoiseScale s N m₀ i*(1-3/(m₀-3*(i:ℝ)))^s.edges.card := by
  unfold bflNoiseScale
  rw [bflNoiseDensity_succ m₀ i h0 hm,mul_pow,mul_assoc]

theorem bflNoiseZeta_succ (N M : ℕ) (γ m₀ : ℝ) (i : ℕ)
    (h0 : 0<m₀) (hm : 0<m₀-3*(i:ℝ)) :
    bflNoiseZeta N M γ m₀ (i+1)=
      bflNoiseZeta N M γ m₀ i/(1-3/(m₀-3*(i:ℝ))) := by
  unfold bflNoiseZeta
  rw [bflNoiseDensity_succ m₀ i h0 hm,div_div]

/-- Exact scored step as a deterministic scale term plus the actual
difference of the two correlated losses. -/
theorem bflNoise_step_exact {N : ℕ} (s t : LadderState) (hs : LadderGood s) (ht : LadderGood t)
    (a b : Fin N) (M : ℕ) (γ m₀ : ℝ) (T : Finset Offer) (z : TrackingState) (u : Offer) :
    let ζ := bflNoiseZeta N M γ m₀ (z.index+1);
    let S := bflNoiseScale s N m₀ (z.index+1);
    let U := bflNoiseScale t N m₀ (z.index+1);
    let X := bflNoiseLoss s hs a b z.graph u/(ζ*S);
    let Y := bflNoiseLoss t ht a b z.graph u/(ζ*U);
    let B := ((bflRootedCopies s hs.1 N a b z.graph:ℝ)/(ζ*S)-
      (bflRootedCopies t ht.1 N a b z.graph:ℝ)/(ζ*U))-bflNoiseScore s t hs ht a b M γ m₀ z;
    bflNoiseScore s t hs ht a b M γ m₀ (trackingNext T ∅ z u)-
      bflNoiseScore s t hs ht a b M γ m₀ z=B-X+Y := by
  dsimp only
  simp only [bflNoiseScore, trackingNext,bflNoiseLoss,rootedExtLoss,rootedExtCount,bflRootedCopies]
  ring

set_option maxHeartbeats 2300000 in
/-- The actual moving scored step, ready for the critical-interval
supermartingale. No fake independent graph and no deterministic
barrier motion included in the noise variance. -/
theorem bflNoise_process_step {N : ℕ} (s t : LadderState) (hs : LadderGood s) (ht : LadderGood t)
    (hRootS : ∀ e∈s.edges,1<e.2) (hRootT : ∀ e∈t.edges,1<e.2)
    (a b : Fin N) (M : ℕ) (γ ε m₀ δ θ C : ℝ) (T : Finset Offer) (z : TrackingState)
    (hnd : z.graph.Nodup) (hO : (ordinaryChoices T z.graph ∅).Nonempty)
    (hm0 : 0<m₀) (hm : 0<m₀-3*(z.index:ℝ))
    (hmS : 6*((s.edges.card+1:ℕ):ℝ)≤m₀-3*(z.index:ℝ))
    (hmT : 6*((t.edges.card+1:ℕ):ℝ)≤m₀-3*(z.index:ℝ))
    (hδ : 0≤δ) (hδ1 : δ≤1/2) (hθ : 0≤θ)
    (hM : (z.graph.toFinset.card:ℝ)=m₀-3*(z.index:ℝ))
    (hRows : ∀ e∈z.graph,
      let D := (N:ℝ)*(bflNoiseDensity m₀ z.index)^2;
      (1-δ)*D≤((trackingWedges T z.graph e).card:ℝ) ∧
      ((trackingWedges T z.graph e).card:ℝ)≤(1+δ)*D)
    (hCS : 6*((s.last+1:ℕ):ℝ)≤C) (hCT : 6*((t.last+1:ℕ):ℝ)≤C)
    (hVS : 216*((s.last+1:ℕ):ℝ)*(s.edges.card:ℝ)≤C)
    (hVT : 216*((t.last+1:ℕ):ℝ)*(t.edges.card:ℝ)≤C)
    (hSmall : 2*θ*(C*bflNoisePinRatio N m₀ ε z.index/bflNoiseZeta N M γ m₀ z.index)≤1)
    (hWS : (bflRootedCopies s hs.1 N a b z.graph:ℝ)≤2*bflNoiseScale s N m₀ z.index)
    (hWT : (bflRootedCopies t ht.1 N a b z.graph:ℝ)≤2*bflNoiseScale t N m₀ z.index)
    (hPinS : ∀ (pin : Fin (s.last+1)) (tip : Fin N),1<pin.val →
      rootedExtCount (bflNoisePinRoster s hs a b pin tip) (bflTestEdges s) z.graph≤
        bflNoisePinCap s N m₀ ε z.index)
    (hPinT : ∀ (pin : Fin (t.last+1)) (tip : Fin N),1<pin.val →
      rootedExtCount (bflNoisePinRoster t ht a b pin tip) (bflTestEdges t) z.graph≤
        bflNoisePinCap t N m₀ ε z.index)
    (hMean : let O := ordinaryChoices T z.graph ∅;
      (∑ u∈O,(bflNoiseScore s t hs ht a b M γ m₀ (trackingNext T ∅ z u)-
        bflNoiseScore s t hs ht a b M γ m₀ z))/(O.card:ℝ)≤0) :
    let O := ordinaryChoices T z.graph ∅;
    (∑ u∈O,Real.exp (θ*(bflNoiseScore s t hs ht a b M γ m₀ (trackingNext T ∅ z u)-
      bflNoiseScore s t hs ht a b M γ m₀ z)))/(O.card:ℝ) ≤
      Real.exp (4*θ^2*(C*bflNoisePinRatio N m₀ ε z.index/
        ((m₀-3*(z.index:ℝ))*(bflNoiseZeta N M γ m₀ z.index)^2))) := by
  classical
  let i := z.index
  let O := ordinaryChoices T z.graph ∅
  let m := m₀-3*(i:ℝ)
  let p := bflNoiseDensity m₀ i
  let D := (N:ℝ)*p^2
  let S := bflNoiseScale s N m₀ i
  let U := bflNoiseScale t N m₀ i
  let S' := bflNoiseScale s N m₀ (i+1)
  let U' := bflNoiseScale t N m₀ (i+1)
  let ζ := bflNoiseZeta N M γ m₀ i
  let ζ' := bflNoiseZeta N M γ m₀ (i+1)
  let A := bflNoisePinRatio N m₀ ε i
  let X (u : Offer) := bflNoiseLoss s hs a b z.graph u/(ζ'*S')
  let Y (u : Offer) := bflNoiseLoss t ht a b z.graph u/(ζ'*U')
  let W := (bflRootedCopies s hs.1 N a b z.graph:ℝ)
  let V := (bflRootedCopies t ht.1 N a b z.graph:ℝ)
  let B := (W/(ζ'*S')-V/(ζ'*U'))-bflNoiseScore s t hs ht a b M γ m₀ z
  have hN : (0:ℝ)<N := by exact_mod_cast (show 0<N by have H:=a.isLt; omega)
  have hp : 0<p := div_pos hm hm0
  have hD : 0<D := by unfold D; positivity
  have hS : 0<S := by unfold S bflNoiseScale; exact mul_pos (pow_pos hN _) (pow_pos hp _)
  have hU : 0<U := by unfold U bflNoiseScale; exact mul_pos (pow_pos hN _) (pow_pos hp _)
  have hA : 0<A := div_pos (Real.rpow_pos_of_pos hN _) hD
  have hζ : 0<ζ := by
    unfold ζ bflNoiseZeta
    exact div_pos (mul_pos (Real.rpow_pos_of_pos hN _) (Real.rpow_pos_of_pos hN _)) hp
  have hS_eq : S'=S*(1-3/m)^s.edges.card := bflNoiseScale_succ s N m₀ i hm0 hm
  have hU_eq : U'=U*(1-3/m)^t.edges.card := bflNoiseScale_succ t N m₀ i hm0 hm
  have hζ_eq : ζ'=ζ/(1-3/m) := bflNoiseZeta_succ N M γ m₀ i hm0 hm
  obtain ⟨_,hζp,hS2,hζm,_⟩ := bflNoise_actual_rescale_jump s.edges.card m S ζ W hmS hS hζ
    (by exact Nat.cast_nonneg _) hWS
  obtain ⟨_,_,hU2,_,_⟩ := bflNoise_actual_rescale_jump t.edges.card m U ζ V hmT hU hζ
    (by exact Nat.cast_nonneg _) hWT
  rw [← hζ_eq] at hζp hζm
  rw [← hS_eq] at hS2
  rw [← hU_eq] at hU2
  have hC : 0≤C := (by positivity : 0≤6*((s.last+1:ℕ):ℝ)).trans hCS
  have hSmall' : 2*|θ| *(C*A/ζ')≤1 := by
    rw [abs_of_nonneg hθ]
    exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) hζ hζm)
      (by positivity)).trans hSmall
  have hPinS' (pin : Fin (s.last+1)) (tip : Fin N) (hp : 1<pin.val) :
      rootedExtCount (bflNoisePinRoster s hs a b pin tip) (bflTestEdges s) z.graph≤A*S := by
    refine (hPinS pin tip hp).trans_eq ?_
    unfold bflNoisePinCap A S bflNoisePinRatio
    ring
  have hPinT' (pin : Fin (t.last+1)) (tip : Fin N) (hp : 1<pin.val) :
      rootedExtCount (bflNoisePinRoster t ht a b pin tip) (bflTestEdges t) z.graph≤A*U := by
    refine (hPinT pin tip hp).trans_eq ?_
    unfold bflNoisePinCap A U bflNoisePinRatio
    ring
  have H := bflNoise_real_signed_step_mgf s t hs ht hRootS hRootT a b T z.graph hnd hO
    m D δ S S' U U' ζ' A θ C hm hD hδ hδ1 hM hRows hS hS2 hU hU2 hζp hA hCS hCT hVS hVT
    hSmall' hWS hWT hPinS' hPinT'
  have hStep (u : Offer) : bflNoiseScore s t hs ht a b M γ m₀ (trackingNext T ∅ z u)-
      bflNoiseScore s t hs ht a b M γ m₀ z=B-X u+Y u :=
    bflNoise_step_exact s t hs ht a b M γ m₀ T z u
  dsimp only at hMean ⊢
  simp_rw [hStep] at hMean ⊢
  have hq : (0:ℝ)<O.card := by exact_mod_cast Finset.card_pos.mpr hO
  have hMean' : B-(∑ u∈O,X u)/(O.card:ℝ)+(∑ u∈O,Y u)/(O.card:ℝ)≤0 := by
    rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,add_div,sub_div,
      mul_div_cancel_left₀ _ hq.ne'] at hMean
    exact hMean
  refine (bflNoise_add_signed_drift O X Y B θ _ hθ hMean' H).trans (Real.exp_le_exp.mpr ?_)
  change 4*θ^2*(C*A/(m*ζ'^2))≤4*θ^2*(C*A/(m*ζ^2))
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) (by positivity)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hζ.le hζm 2) hm.le)) (by positivity)

end JSP960.BookPrivateCavity

