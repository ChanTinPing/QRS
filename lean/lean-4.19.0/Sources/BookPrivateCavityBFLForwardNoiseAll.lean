module

public import BookPrivateCavityBFLForwardNoiseLocal
public import BookPrivateCavityBFLForwardNoiseMGF
@[expose] public section

namespace JSP960.BookPrivateCavity
open JSP960.RemovalTerminalLaw JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookJointSurvival
open Filter Real

set_option maxHeartbeats 2000000 in
theorem eventually_bflNoise_all_pins (s : LadderState) (hs : LadderGood s)
    (hi : LadderIncomingTwo s) (hRoot : ∀ e∈s.edges,1<e.2) {ε k : ℝ}
    (he : 0<ε) (_hk : 0≤k) :
    ∀ᶠ N : ℕ in atTop, ∀ (a b : Fin N) (T : Finset Offer) (good : ℕ→Graph→Prop)
      (x : TrackingState) (m₀ δ : ℝ) (n : ℕ), x.index=0 → n≤N^2 →
      1≤m₀-3*(n:ℝ) → 0≤δ → δ*(Real.log m₀-Real.log (m₀-3*(n:ℝ)))≤1 →
      1≤(N:ℝ)*(bflNoiseDensity m₀ n)^2 →
      (∀ i G, good i G → G.Nodup ∧
        (G.toFinset.card:ℝ)=m₀-3*(i:ℝ) ∧ G.toFinset.Nonempty ∧ (∀ e∈G,e.1<e.2) ∧
        (∀ e∈G,(1-δ)*(((N:ℝ)/m₀^2)*(m₀-3*(i:ℝ))^2)≤((trackingWedges T G e).card:ℝ) ∧
          ((trackingWedges T G e).card:ℝ)≤(1+δ)*(((N:ℝ)/m₀^2)*(m₀-3*(i:ℝ))^2))) →
      trackingHit T ∅ (fun z => ¬good z.index z.graph) (fun z => z.index≤n ∧
        good z.index z.graph ∧
        ∃ (pin : Fin (s.last+1)) (tip : Fin N), 1<pin.val ∧ bflNoisePinCap s N m₀ ε z.index ≤
          rootedExtCount (bflNoisePinRoster s hs a b pin tip) (bflTestEdges s) z.graph)
        n x≤(N:ℝ)^(-k) := by
  classical
  obtain ⟨r,hr⟩ := exists_nat_gt ((k+4)/ε)
  have hr' : k+4<ε*(r:ℝ) := by rw [mul_comm]; exact (div_lt_iff₀ he).mp hr
  let L := 1+r*(s.last+1)
  let q := s.edges.card
  let C := Real.exp (((r*q:ℕ):ℝ)*(5+((r*q:ℕ):ℝ))) * ((((2*(L:ℝ))^(s.last-1)))^r)
  have hC := tendsto_natCast_atTop_atTop.eventually
    ((tendsto_rpow_atTop (sub_pos.mpr hr')).eventually_ge_atTop C)
  filter_upwards [eventually_ge_atTop (2*(s.last+1)),hC] with N hN hCx
  intro a b T good x m₀ δ n hx hn hm hδ hlog hCut hg
  let pins := (Finset.univ \ bflNoiseRoots s).product (Finset.univ : Finset (Fin N))
  let Bad (i : ℕ) (c : Fin (s.last+1)×Fin N) (g : Graph) :=
    bflNoisePinCap s N m₀ ε i ≤ rootedExtCount (bflNoisePinRoster s hs a b c.1 c.2) (bflTestEdges s) g
  have hN0 : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hN1 : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  have hm0 : 0<m₀ := by linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hp : 0<bflNoiseDensity m₀ n := div_pos (by linarith only [hm]) hm0
  have hPow : C*((N:ℝ)^(-ε))^r≤(N:ℝ)^(-k-4) := by
    refine (mul_le_mul_of_nonneg_right hCx (by positivity)).trans_eq ?_
    rw [← Real.rpow_natCast,← Real.rpow_mul hN0.le,← Real.rpow_add hN0]
    congr 1
    ring
  have H := guardedHostMean_union_time_pin T good Bad pins n x hx ((N:ℝ)^(-k-4)) ?_
  · refine (trackingHit_mono T ∅ _ _ _ ?_ n x).trans (H.trans ?_)
    · rintro z ⟨hz, hgood, pin, tip, hFree, hC⟩
      refine ⟨(z.index,pin,tip),Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),?_⟩,rfl,hgood,hC⟩
      exact Finset.mem_product.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun hc =>
        (not_le_of_gt hFree) ((Finset.mem_filter.mp hc).2)⟩,Finset.mem_univ _⟩
    · have hn' : (n:ℝ)≤(N:ℝ)^2 := by exact_mod_cast hn
      have hn1 : (n+1:ℝ)≤2*(N:ℝ)^2 := by nlinarith only [hn',hN1]
      have hNb : (2:ℝ)*((s.last+1:ℕ):ℝ)≤N := by exact_mod_cast hN
      have hCard : ((pins.card:ℕ):ℝ)=(s.last-1:ℕ)*(N:ℝ) := by
        simp [pins,Finset.card_product,bflNoise_free_card s hs]
      have hM : (n+1:ℝ)*(pins.card:ℝ)≤(N:ℝ)^4 := by
        rw [hCard]
        have hS : ((s.last-1:ℕ):ℝ)≤((s.last+1:ℕ):ℝ) := by exact_mod_cast (show s.last-1≤s.last+1 by omega)
        have h := mul_le_mul hn1
          (mul_le_mul_of_nonneg_right (show ((s.last-1:ℕ):ℝ)≤(N:ℝ)/2 by linarith only [hNb,hS]) hN0.le)
          (by positivity) (by positivity)
        exact h.trans_eq (by ring)
      refine (mul_le_mul_of_nonneg_right hM (Real.rpow_nonneg hN0.le _)).trans_eq ?_
      rw [← Real.rpow_natCast,← Real.rpow_add hN0]
      congr 1
      norm_num
  · intro i hi c hc
    obtain ⟨hpin,_⟩ := Finset.mem_product.mp hc
    have hpin' : 1<c.1.val := by
      by_contra! h
      exact (Finset.mem_sdiff.mp hpin).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    have hi' : (i:ℝ)≤n := by exact_mod_cast hi
    have hmi : 1≤m₀-3*(i:ℝ) := by linarith only [hm,hi']
    have hm01 : (m₀-3*(n:ℝ))≤m₀-3*(i:ℝ) := by linarith only [hi']
    have hpi : bflNoiseDensity m₀ n≤bflNoiseDensity m₀ i :=
      div_le_div_of_nonneg_right hm01 hm0.le
    have hCutI := hCut.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le hpi 2) hN0.le)
    have hLogI := (mul_le_mul_of_nonneg_left (sub_le_sub_left
      (Real.log_le_log (by linarith only [hm]) hm01) _) hδ).trans hlog
    exact (bflNoise_local_pin_probability s hs ‹LadderIncomingTwo s› hRoot a b c.1 hpin' c.2 T x.graph good
      m₀ δ ε i r hmi hδ hLogI hCutI hg).trans hPow

end JSP960.BookPrivateCavity

