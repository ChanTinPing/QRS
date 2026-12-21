module

public import RemovalTerminalLawEarlyTrackingBFLMomentIterate
@[expose] public section

namespace JSP960.RemovalTerminalLaw
open TerminalInvariants RemovalProcess
open scoped BigOperators

noncomputable local instance (P : Prop) : Decidable P := Classical.propDecidable P

def bflMomentSeedValid (V : Finset ℕ) (W : Finset Edge) : Prop :=
  ∀ e∈W,e.1<e.2 ∧ e.1∈V ∧ e.2∈V

theorem guarded_union_spread_uniform_size (T : Finset Offer) (V : Finset ℕ)
    (good : ℕ→Graph→Prop) (g : Graph) (m₀ δ K : ℝ) (n M : ℕ)
    (hm : 0<m₀-3*(n:ℝ)) (hδ : 0≤δ) (hK : 0<K)
    (hg : ∀ i G,good i G → G.Nodup ∧
      (G.toFinset.card:ℝ)=m₀-3*(i:ℝ) ∧ G.toFinset.Nonempty ∧ (∀ e∈G,e.1<e.2) ∧
      (∀ e∈G,(1-δ)*(K*(m₀-3*(i:ℝ))^2)≤((trackingWedges T G e).card:ℝ) ∧
         ((trackingWedges T G e).card:ℝ)≤(1+δ)*(K*(m₀-3*(i:ℝ))^2)))
    (W : Finset Edge) (hC : W.card≤M) (hvalid : bflMomentSeedValid V W) :
    let m := m₀-3*(n:ℝ)
    let p := m/m₀
    let e := 2*δ*(Real.log m₀-Real.log m)+(M:ℝ)/(K*m^2)+3/m
    guardedSeedSurvival T W good n 0 g≤Real.exp ((M:ℝ)*e)*p^W.card := by
  let m := m₀-3*(n:ℝ)
  let p := m/m₀
  let e := 2*δ*(Real.log m₀-Real.log m)+(M:ℝ)/(K*m^2)+3/m
  have hdegree (v : ℕ) (_hv : v∈V) : ((seedNeighborSet W V v).card:ℝ)≤(M:ℝ) := by
    rw [seedNeighborSet_card_incidence W V v hvalid]
    exact_mod_cast (Finset.card_filter_le _ _).trans hC
  have H := guarded_seed_spread_bounded_degree T W V hvalid good g m₀ δ K M n hm hδ hK
    (by positivity) hdegree hg
  change _≤p^W.card*Real.exp ((W.card:ℝ)*e) at H
  have hm' : 0<m := hm
  have hm₀ : 0<m₀ := by dsimp [m] at hm'; linarith [Nat.cast_nonneg (α:=ℝ) n]
  have he : 0≤e := by
    have hlog : 0≤Real.log m₀-Real.log m := sub_nonneg.mpr
      (Real.log_le_log hm' (by dsimp [m]; linarith only [Nat.cast_nonneg (α:=ℝ) n]))
    dsimp [e]
    positivity
  have hw : (W.card:ℝ)≤M := by exact_mod_cast hC
  have ha : 0≤p^W.card := pow_nonneg (div_nonneg hm'.le hm₀.le) _
  change _≤Real.exp ((M:ℝ)*e)*p^W.card
  rw [mul_comm]
  exact H.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hw he)) ha)

/-- Finite Markov bound for a genuinely guarded outer/side host statistic. -/
theorem guardedHostMean_markov_power (T : Finset Offer) (good : ℕ→Graph→Prop)
    (f : Graph→ℝ) (hf : ∀ g,0≤f g) (a C : ℝ) (ha : 0<a) (k n i : ℕ) (g : Graph)
    (H : guardedHostMean T good (fun g => (f g)^k) n i g≤C) :
    guardedHostMean T good (fun g => if a≤f g then 1 else 0) n i g≤C/a^k := by
  have hpos : 0<a^k := pow_pos ha _
  have h (g : Graph) : (if a≤f g then (1:ℝ) else 0) ≤ (1/a^k)*(f g)^k := by
    rw [one_div,mul_comm,←div_eq_mul_inv]
    split
    · next H =>
      exact (le_div_iff₀ hpos).mpr (by simpa using pow_le_pow_left₀ ha.le H k)
    · exact div_nonneg (pow_nonneg (hf g) _) hpos.le
  apply (guardedHostMean_mono T good _ _ h n i g).trans
  rw [guardedHostMean_mul,one_div,mul_comm,←div_eq_mul_inv]
  exact div_le_div_of_nonneg_right H hpos.le

set_option maxHeartbeats 900000 in
theorem guarded_pin_tail_of_attachment {I L : Type*} [DecidableEq L]
    (A : Finset I) (S : I→Finset Edge) (labels : I→Finset L)
    (V : Finset ℕ) (U₀ : Finset L) (T : Finset Offer)
    (good : ℕ→Graph→Prop) (g : Graph) (m₀ δ K B a : ℝ)
    (n k h r M : ℕ) (hm : 0<m₀-3*(n:ℝ)) (hδ : 0≤δ) (hK : 0<K) (hB : 0≤B) (ha : 0<a)
    (hg : ∀ i G,good i G → G.Nodup ∧
      (G.toFinset.card:ℝ)=m₀-3*(i:ℝ) ∧ G.toFinset.Nonempty ∧ (∀ e∈G,e.1<e.2) ∧
      (∀ e∈G,(1-δ)*(K*(m₀-3*(i:ℝ))^2)≤((trackingWedges T G e).card:ℝ) ∧
         ((trackingWedges T G e).card:ℝ)≤(1+δ)*(K*(m₀-3*(i:ℝ))^2)))
    (hE : ∀ f∈A,(S f).card≤r ∧ bflMomentSeedValid V (S f))
    (hsize : ∀ f∈A,(labels f).card≤h) (hres : U₀.card+k*h≤M)
    (valid : Finset L→Finset Edge→Prop) (hstart : valid U₀ ∅)
    (hvalid : ∀ U W f,valid U W → f∈A → valid (U∪labels f) (W∪S f))
    (hstep : ∀ U W,valid U W → U.card≤M →
      (∑ f∈A,((m₀-3*(n:ℝ))/m₀)^(S f \ W).card)≤B) :
    let m := m₀-3*(n:ℝ)
    let e := 2*δ*(Real.log m₀-Real.log m)+(k*r:ℕ)/(K*m^2)+3/m
    guardedHostMean T good (fun g => if a≤rootedExtCount A S g then 1 else 0) n 0 g≤
      Real.exp ((k*r:ℕ)*e)*(B/a)^k := by
  let m := m₀-3*(n:ℝ)
  let p := m/m₀
  let e := 2*δ*(Real.log m₀-Real.log m)+(k*r:ℕ)/(K*m^2)+3/m
  let C := Real.exp ((k*r:ℕ)*e)
  have hm₀ : 0<m₀ := by linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hp : 0≤p := div_nonneg hm.le hm₀.le
  have HB := rootedAttachWeight_iterate A S labels p B hp hB valid M h hsize hvalid hstep
    k U₀ ∅ hres hstart
  have HM := guardedSeedMomentSum_from_valid_spread A S T good n 0 g p C (k*r) r
    (fun f hf => (hE f hf).1) (bflMomentSeedValid V)
    (by
      intro W hW f hf ed he
      rcases Finset.mem_union.mp he with he|he
      · exact hW ed he
      · exact (hE f hf).2 ed he)
    (guarded_union_spread_uniform_size T V good g m₀ δ K n (k*r) hm hδ hK hg)
    k ∅ (by simp) (by simp [bflMomentSeedValid])
  simp only [Finset.card_empty,pow_zero,mul_one,guardedSeedMomentSum_empty] at HM
  have HM' := HM.trans (mul_le_mul_of_nonneg_left HB (Real.exp_nonneg _))
  have G := guardedHostMean_markov_power T good (rootedExtCount A S)
    (by intro G; unfold rootedExtCount; positivity) a (C*B^k) ha k n 0 g HM'
  change _≤C*(B/a)^k
  rw [div_pow,←mul_div_assoc]
  exact G

end JSP960.RemovalTerminalLaw
