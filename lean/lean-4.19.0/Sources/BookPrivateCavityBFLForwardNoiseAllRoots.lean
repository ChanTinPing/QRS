module

public import BookPrivateCavityBFLForwardNoiseFinal
@[expose] public section

namespace JSP960.BookPrivateCavity
open JSP960.RemovalTerminalLaw JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookJointSurvival
open Filter Real
open scoped BigOperators

set_option maxHeartbeats 1200000 in
/-- All ordered root pairs for the normal ladder noise have a common
stopped pin exception with arbitrary polynomial failure order. -/
theorem eventually_bflNoise_all_root_pins (s : LadderState) (hs : LadderGood s)
    (hi : LadderIncomingTwo s) (hRoot : ∀ e∈s.edges,1<e.2) {ε k : ℝ}
    (he : 0<ε) (hk : 0≤k) :
    ∀ᶠ N : ℕ in atTop, ∀ (T : Finset Offer) (good : ℕ→Graph→Prop)
      (x : TrackingState) (m₀ δ : ℝ) (n : ℕ), x.index=0 → n≤N^2 →
      1≤m₀-3*(n:ℝ) → 0≤δ → δ*(Real.log m₀-Real.log (m₀-3*(n:ℝ)))≤1 →
      1≤(N:ℝ)*(bflNoiseDensity m₀ n)^2 →
      (∀ i G, good i G → G.Nodup ∧
        (G.toFinset.card:ℝ)=m₀-3*(i:ℝ) ∧ G.toFinset.Nonempty ∧ (∀ e∈G,e.1<e.2) ∧
        (∀ e∈G,(1-δ)*(((N:ℝ)/m₀^2)*(m₀-3*(i:ℝ))^2)≤((trackingWedges T G e).card:ℝ) ∧
          ((trackingWedges T G e).card:ℝ)≤(1+δ)*(((N:ℝ)/m₀^2)*(m₀-3*(i:ℝ))^2))) →
      trackingHit T ∅ (fun z => ¬good z.index z.graph) (fun z => z.index≤n ∧
        good z.index z.graph ∧
        ∃ (a b : Fin N) (pin : Fin (s.last+1)) (tip : Fin N), 1<pin.val ∧ bflNoisePinCap s N m₀ ε z.index ≤
          rootedExtCount (bflNoisePinRoster s hs a b pin tip) (bflTestEdges s) z.graph)
        n x≤(N:ℝ)^(-k) := by
  classical
  filter_upwards [eventually_ge_atTop (1:ℕ),
    eventually_bflNoise_all_pins s hs hi hRoot he (show 0≤k+2 by linarith)] with N hN hBound
  intro T good x m₀ δ n hx hn hm hδ hlog hCut hg
  let R : Finset (Fin N×Fin N) := Finset.univ
  let P (ab : Fin N×Fin N) (z : TrackingState) := z.index≤n ∧ good z.index z.graph ∧
    ∃ (pin : Fin (s.last+1)) (tip : Fin N),1<pin.val ∧
      bflNoisePinCap s N m₀ ε z.index ≤ rootedExtCount (bflNoisePinRoster s hs ab.1 ab.2 pin tip)
        (bflTestEdges s) z.graph
  have hmN : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  refine (trackingHit_mono T ∅ (fun z => ¬good z.index z.graph) _ _ ?_ n x).trans
    ((trackingHit_union R T ∅ (fun z => ¬good z.index z.graph) P n x).trans ?_)
  · rintro z ⟨hi,hG,a,b,pin,tip,hp,hh⟩
    exact ⟨(a,b),Finset.mem_univ _,hi,hG,pin,tip,hp,hh⟩
  · calc
      _ ≤ ∑ ab∈R, (N:ℝ)^(-(k+2)) :=
        Finset.sum_le_sum (fun ab _ => hBound ab.1 ab.2 T good x m₀ δ n hx hn hm hδ hlog hCut hg)
      _ = (N:ℝ)^(-k) := by
        rw [Finset.sum_const,nsmul_eq_mul]
        simp only [R,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
        rw [←pow_two,←Real.rpow_natCast,←Real.rpow_add hmN]
        congr 1
        norm_num

end JSP960.BookPrivateCavity

