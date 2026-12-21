module

public import BookPrivateCavityBFLForwardNoiseProcess
@[expose] public section

namespace JSP960.BookPrivateCavity
open JSP960.RemovalTerminalLaw JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookJointSurvival

set_option maxHeartbeats 1400000 in
theorem bflNoise_process_entrance {N : ℕ} (s t : LadderState) (hs : LadderGood s) (ht : LadderGood t)
    (hRootS : ∀ e∈s.edges,1<e.2) (hRootT : ∀ e∈t.edges,1<e.2)
    (a b : Fin N) (M : ℕ) (γ ε m₀ C : ℝ) (T : Finset Offer) (z : TrackingState) (u : Offer)
    (hnd : z.graph.Nodup) (hε : 0≤ε)
    (hNmass : (N:ℝ)≤m₀-3*(z.index:ℝ)) (hm0 : 0<m₀) (hm : 0<m₀-3*(z.index:ℝ))
    (hmS : 6*((s.edges.card+1:ℕ):ℝ)≤m₀-3*(z.index:ℝ))
    (hmT : 6*((t.edges.card+1:ℕ):ℝ)≤m₀-3*(z.index:ℝ))
    (hC : (12*((s.edges.card+1:ℕ):ℝ)+12*((t.edges.card+1:ℕ):ℝ)+
       6*((s.last+1:ℕ):ℝ)+6*((t.last+1:ℕ):ℝ))≤C)
    (hWS : (bflRootedCopies s hs.1 N a b z.graph:ℝ)≤2*bflNoiseScale s N m₀ z.index)
    (hWT : (bflRootedCopies t ht.1 N a b z.graph:ℝ)≤2*bflNoiseScale t N m₀ z.index)
    (hPinS : ∀ (pin : Fin (s.last+1)) (tip : Fin N),1<pin.val →
      rootedExtCount (bflNoisePinRoster s hs a b pin tip) (bflTestEdges s) z.graph≤
        bflNoisePinCap s N m₀ ε z.index)
    (hPinT : ∀ (pin : Fin (t.last+1)) (tip : Fin N),1<pin.val →
      rootedExtCount (bflNoisePinRoster t ht a b pin tip) (bflTestEdges t) z.graph≤
        bflNoisePinCap t N m₀ ε z.index) :
    |bflNoiseScore s t hs ht a b M γ m₀ (trackingNext T ∅ z u)-bflNoiseScore s t hs ht a b M γ m₀ z|≤
      C*bflNoisePinRatio N m₀ ε z.index/bflNoiseZeta N M γ m₀ z.index := by
  let i := z.index
  let m := m₀-3*(i:ℝ)
  let p := bflNoiseDensity m₀ i
  let S := bflNoiseScale s N m₀ i
  let U := bflNoiseScale t N m₀ i
  let ζ := bflNoiseZeta N M γ m₀ i
  let A := bflNoisePinRatio N m₀ ε i
  have hN0 : 0<N := by have H:=a.isLt; omega
  have hN : (0:ℝ)<N := by exact_mod_cast hN0
  have hN1 : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  have hp : 0<p := div_pos hm hm0
  have hp1 : p≤1 := (div_le_one₀ hm0).mpr (by dsimp [m,i]; linarith [Nat.cast_nonneg (α:=ℝ) z.index])
  have hD : 0<(N:ℝ)*p^2 := by positivity
  have hS : 0<S := by unfold S bflNoiseScale; exact mul_pos (pow_pos hN _) (pow_pos hp _)
  have hU : 0<U := by unfold U bflNoiseScale; exact mul_pos (pow_pos hN _) (pow_pos hp _)
  have hA : 0<A := div_pos (Real.rpow_pos_of_pos hN _) hD
  have hζ : 0<ζ := by
    unfold ζ bflNoiseZeta
    exact div_pos (mul_pos (Real.rpow_pos_of_pos hN _) (Real.rpow_pos_of_pos hN _)) hp
  have hA' : 1/m≤A := by
    calc
      _≤1/(N:ℝ) := div_le_div_of_nonneg_left (by norm_num) hN hNmass
      _≤1/((N:ℝ)*p^2) := div_le_div_of_nonneg_left (by norm_num) hD
        (by simpa using mul_le_mul_of_nonneg_left (show p^2≤1 from pow_le_one₀ hp.le hp1) hN.le)
      _≤A := div_le_div_of_nonneg_right (Real.one_le_rpow hN1 hε) hD.le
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
  unfold bflNoiseScore
  simp only [trackingNext]
  rw [bflNoiseZeta_succ N M γ m₀ i hm0 hm,bflNoiseScale_succ s N m₀ i hm0 hm,
    bflNoiseScale_succ t N m₀ i hm0 hm]
  exact (bflNoise_entrance_jump_actual s t hs ht hRootS hRootT a b z.graph hnd u m S U ζ A
    hmS hmT hS hU hζ hA hA' hWS hWT hPinS' hPinT').trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC hA.le) hζ.le)

end JSP960.BookPrivateCavity

