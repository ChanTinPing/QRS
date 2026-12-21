module

public import BookPrivateCavityBFLForwardNoiseProcessEntrance
@[expose] public section

namespace JSP960.BookPrivateCavity
open JSP960.RemovalTerminalLaw JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookJointSurvival
open scoped BigOperators

structure BFLNoisePhysicalGuard {N : ℕ} (s t : LadderState) (hs : LadderGood s) (ht : LadderGood t)
    (a b : Fin N) (m₀ δ ε : ℝ) (T : Finset Offer) (z : TrackingState) : Prop where
  nodup : z.graph.Nodup
  mass : (z.graph.toFinset.card:ℝ)=m₀-3*(z.index:ℝ)
  rows : ∀ e∈z.graph, let D := (N:ℝ)*(bflNoiseDensity m₀ z.index)^2;
     (1-δ)*D≤((trackingWedges T z.graph e).card:ℝ) ∧
      ((trackingWedges T z.graph e).card:ℝ)≤(1+δ)*D
  countS : (bflRootedCopies s hs.1 N a b z.graph:ℝ)≤2*bflNoiseScale s N m₀ z.index
  countT : (bflRootedCopies t ht.1 N a b z.graph:ℝ)≤2*bflNoiseScale t N m₀ z.index
  pinS : ∀ (pin : Fin (s.last+1)) (tip : Fin N), 1<pin.val →
      rootedExtCount (bflNoisePinRoster s hs a b pin tip) (bflTestEdges s) z.graph≤
        bflNoisePinCap s N m₀ ε z.index
  pinT : ∀ (pin : Fin (t.last+1)) (tip : Fin N), 1<pin.val →
      rootedExtCount (bflNoisePinRoster t ht a b pin tip) (bflTestEdges t) z.graph≤
        bflNoisePinCap t N m₀ ε z.index

def bflNoisePairConstant (s t : LadderState) : ℝ :=
  12*((s.edges.card+1:ℕ):ℝ)+12*((t.edges.card+1:ℕ):ℝ)+
  6*((s.last+1:ℕ):ℝ)+6*((t.last+1:ℕ):ℝ)+
  216*((s.last+1:ℕ):ℝ)*(s.edges.card:ℝ)+216*((t.last+1:ℕ):ℝ)*(t.edges.card:ℝ)

set_option maxHeartbeats 2800000 in
/-- The whole Cauchy–Schwarz / jump-to-strip stochastic stage is
instantiated with actual accepted triangles and a true moving
signed ladder score. The only remaining drift input is nonpositive
one-step mean in this strip. -/
theorem bflNoise_actual_critical_strip {N : ℕ}
    (s t : LadderState) (hs : LadderGood s) (ht : LadderGood t)
    (hRootS : ∀ e∈s.edges,1<e.2) (hRootT : ∀ e∈t.edges,1<e.2)
    (a b : Fin N) (M : ℕ) (γ ε m₀ δ θ lo up J : ℝ) (T : Finset Offer)
    (stop : TrackingState→Prop) (x : TrackingState) (n : ℕ)
    (hε : 0≤ε) (hδ : 0≤δ) (hδ1 : δ≤1/2) (hθ : 0≤θ) (hlo : lo≤up)
    (hm : 0<m₀-3*(n:ℝ)) (hNmass : (N:ℝ)≤m₀-3*(n:ℝ))
    (hmS : 6*((s.edges.card+1:ℕ):ℝ)≤m₀-3*(n:ℝ))
    (hmT : 6*((t.edges.card+1:ℕ):ℝ)≤m₀-3*(n:ℝ))
    (hCut : (N:ℝ)^(-(1/2:ℝ)+1/(M:ℝ))≤bflNoiseDensity m₀ n)
    (hSmall : 2*θ*(bflNoisePairConstant s t*(N:ℝ)^(ε+γ-2/(M:ℝ)))≤1)
    (hJ : bflNoisePairConstant s t*(N:ℝ)^(ε+γ-2/(M:ℝ))≤J)
    (hInit : bflNoiseScore s t hs ht a b M γ m₀ x<lo)
    (hGuard : ∀ z : TrackingState,¬stop z → z.index<n →
      BFLNoisePhysicalGuard s t hs ht a b m₀ δ ε T z)
    (hDrift : ∀ z : TrackingState,¬stop z → z.index<n →
      lo≤bflNoiseScore s t hs ht a b M γ m₀ z → bflNoiseScore s t hs ht a b M γ m₀ z<up →
      (ordinaryChoices T z.graph ∅).Nonempty →
      (∑ u∈ordinaryChoices T z.graph ∅,(bflNoiseScore s t hs ht a b M γ m₀ (trackingNext T ∅ z u)-
        bflNoiseScore s t hs ht a b M γ m₀ z))/((ordinaryChoices T z.graph ∅).card:ℝ)≤0) :
    let q (i : ℕ) := 4*θ^2*(bflNoisePairConstant s t*(N:ℝ)^(ε+2*γ-2/(M:ℝ))/
      (m₀-3*((min i n:ℕ):ℝ)));
    trackingHit T ∅ (fun z => stop z ∨ n≤z.index)
      (fun z => z.index≤n ∧ up≤bflNoiseScore s t hs ht a b M γ m₀ z) n x ≤
      (n:ℝ)*Real.exp (-θ*(up-lo-J)+∑ i ∈ Finset.range n,q i) := by
  let C := bflNoisePairConstant s t
  let q (i : ℕ) := 4*θ^2*(C*(N:ℝ)^(ε+2*γ-2/(M:ℝ))/(m₀-3*((min i n:ℕ):ℝ)))
  have hN : (0:ℝ)<N := by exact_mod_cast (show 0<N by have H:=a.isLt; omega)
  have hm0 : 0<m₀ := by linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hC : 0≤C := by unfold C bflNoisePairConstant; positivity
  have hCmS : 6*((s.last+1:ℕ):ℝ)≤C := by
    unfold C bflNoisePairConstant
    apply sub_nonneg.mp
    ring_nf
    positivity
  have hCmT : 6*((t.last+1:ℕ):ℝ)≤C := by
    unfold C bflNoisePairConstant
    apply sub_nonneg.mp
    ring_nf
    positivity
  have hCvS : 216*((s.last+1:ℕ):ℝ)*(s.edges.card:ℝ)≤C := by
    unfold C bflNoisePairConstant
    apply sub_nonneg.mp
    ring_nf
    positivity
  have hCvT : 216*((t.last+1:ℕ):ℝ)*(t.edges.card:ℝ)≤C := by
    unfold C bflNoisePairConstant
    apply sub_nonneg.mp
    ring_nf
    positivity
  have hCa : (12*((s.edges.card+1:ℕ):ℝ)+12*((t.edges.card+1:ℕ):ℝ)+
       6*((s.last+1:ℕ):ℝ)+6*((t.last+1:ℕ):ℝ))≤C := by
    unfold C bflNoisePairConstant
    apply sub_nonneg.mp
    ring_nf
    positivity
  have hI (i : ℕ) (hi : i≤n) : (m₀-3*(n:ℝ))≤m₀-3*(i:ℝ) := by
    have hi' : (i:ℝ)≤n := by exact_mod_cast hi
    linarith only [hi']
  have hP (i : ℕ) (hi : i≤n) :
    let A := bflNoisePinRatio N m₀ ε i;
    let ζ := bflNoiseZeta N M γ m₀ i;
    A/ζ^2=(N:ℝ)^(ε+2*γ-2/(M:ℝ)) ∧ A/ζ≤(N:ℝ)^(ε+γ-2/(M:ℝ)) := by
    have H : (N:ℝ)^(-(1/2:ℝ)+1/(M:ℝ))≤bflNoiseDensity m₀ i :=
      hCut.trans (div_le_div_of_nonneg_right (hI i hi) hm0.le)
    exact bflNoise_moving_density_power M (ε:=ε) (γ:=γ) hN H
  have hQ (i : ℕ) : 0≤q i := by
    have hi := hI (min i n) (Nat.min_le_right ..)
    have hm' : 0<m₀-3*((min i n:ℕ):ℝ) := hm.trans_le hi
    unfold q
    positivity
  apply trackingHit_critical_interval T ∅ stop _ lo up J θ q n x hlo hθ hQ hInit
  · intro z hz hi hL hU hO
    have G := hGuard z hz hi
    have hm' := hI z.index hi.le
    obtain ⟨hp,hu⟩ := hP z.index hi.le
    have Hsmall : 2*θ*(C*bflNoisePinRatio N m₀ ε z.index/bflNoiseZeta N M γ m₀ z.index)≤1 := by
      rw [mul_div_assoc]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu hC) (by positivity)).trans hSmall
    have H := bflNoise_process_step s t hs ht hRootS hRootT a b M γ ε m₀ δ θ C T z G.nodup hO
      hm0 (hm.trans_le hm') (hmS.trans hm') (hmT.trans hm') hδ hδ1 hθ G.mass G.rows
      hCmS hCmT hCvS hCvT Hsmall G.countS G.countT G.pinS G.pinT
      (hDrift z hz hi hL hU hO)
    refine H.trans (Real.exp_le_exp.mpr ?_)
    unfold q
    rw [min_eq_left hi.le]
    rw [div_mul_eq_div_div_swap, mul_div_assoc, hp]
  · intro z hz hi hL u _
    have G := hGuard z hz hi
    have hm' := hI z.index hi.le
    obtain ⟨_,hu⟩ := hP z.index hi.le
    have H := bflNoise_process_entrance s t hs ht hRootS hRootT a b M γ ε m₀ C T z u
      G.nodup hε (hNmass.trans hm') hm0 (hm.trans_le hm') (hmS.trans hm') (hmT.trans hm')
      hCa G.countS G.countT G.pinS G.pinT
    have H' := (le_abs_self _).trans H
    rw [mul_div_assoc] at H'
    have H'' := H'.trans ((mul_le_mul_of_nonneg_left hu hC).trans hJ)
    linarith only [hL,H'']

end JSP960.BookPrivateCavity

