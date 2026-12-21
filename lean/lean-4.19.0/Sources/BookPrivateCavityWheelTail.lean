module

public import BookPrivateCavityWheelMartingale
@[expose] public section

namespace JSP960.BookPrivateCavity
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped BigOperators

noncomputable local instance : DecidableEq Offer := Classical.decEq _

theorem ordinary_choices_empty_eq_live (T : Finset Offer) (g : Graph) :
    ordinaryChoices T g ∅ = liveProposals T g := by
  ext t
  simp [ordinaryChoices,liveProposals,touches]

noncomputable def wheelLossCap (r Δ : ℕ) : ℝ := (3*(r+3)*Δ^(r+2) : ℕ)

noncomputable def wheelScoreBudget (r : ℕ) (θ mass D ξ Ymax : ℝ) (Δ : ℕ) : ℝ :=
  let b := 2*(r+3)
  let q := (mass-3)^b
  θ * (Ymax * motifRelativeHazardError mass D ξ b) / q +
    wheelLossCap r Δ * (θ/q)^2 *
      (Ymax * (3/mass) * ((b:ℝ)*(1+ξ)/(1-ξ)))

theorem wheelScoreBudget_nonneg {r Δ : ℕ} {θ mass D ξ Ymax : ℝ}
    (hθ : 0 ≤ θ) (hm : 3 < mass) (hD : 0 < D) (hξ : 0 ≤ ξ) (hξ' : ξ < 1) (hY : 0 ≤ Ymax) :
    0 ≤ wheelScoreBudget r θ mass D ξ Ymax Δ := by
  have hm' : 0 < mass := by linarith
  have hq : 0 < mass-3 := sub_pos.mpr hm
  have hξ0 : 0 < 1-ξ := sub_pos.mpr hξ'
  unfold wheelScoreBudget motifRelativeHazardError wheelLossCap
  positivity

/-- Signed upper/lower first exit on the same actual chronological chain.
The hypotheses describe only the common stopped codegree/size guard and
finite deterministic scalar budgets; there is no separate wheel probability
or surrogate process assumption. -/
theorem wheel_tracking_first_exit
    {N r hub : ℕ} (all : Finset (WheelEmbedding N r hub)) (T : Finset Offer)
    (stop : TrackingState → Prop) (mass D ξ Ymax : ℕ → ℝ) (Δ : ℕ → ℕ)
    (θ a σ : ℝ) (hθ : 0 ≤ θ) (hσ : |σ| = 1)
    (n : ℕ) (s : TrackingState) (h0 : s.index = 0)
    (hnum : ∀ i < n, 3 < mass i ∧ mass (i+1) = mass i-3 ∧
      0 < D i ∧ 0 ≤ ξ i ∧ ξ i < 1 ∧ 0 ≤ Ymax i ∧
      (2*(r+3):ℕ) ≤ (1-ξ i)*D i ∧ 0 < wheelLossCap r (Δ i) ∧
      θ * wheelLossCap r (Δ i) ≤ (mass i-3)^(2*(r+3)))
    (hState : ∀ z, ¬stop z → z.index < n →
      σ*normalizedMotif all wheelRequired mass (2*(r+3)) z < a →
      z.graph.Nodup ∧ mass z.index = (z.graph.toFinset.card:ℝ) ∧
      (∀ e ∈ z.graph.toFinset, e.1 ≠ e.2) ∧
      (∀ t, Eligible z.graph t → t ∈ T) ∧
      ((motifLive all wheelRequired z.graph).card : ℝ) ≤ Ymax z.index ∧
      (∀ e ∈ z.graph.toFinset,
        |((edgeHitChoices (liveProposals T z.graph) e).card : ℝ)-D z.index| ≤ ξ z.index*D z.index ∧
        (edgeHitChoices (liveProposals T z.graph) e).card ≤ Δ z.index)) :
    let score := fun z => σ*normalizedMotif all wheelRequired mass (2*(r+3)) z
    trackingHit T ∅ (fun z => stop z ∨ n ≤ z.index)
      (fun z => z.index ≤ n ∧ a ≤ score z) n s ≤
      Real.exp (-θ*(a-score s) + ∑ i ∈ Finset.range n,
        wheelScoreBudget r θ (mass i) (D i) (ξ i) (Ymax i) (Δ i)) := by
  classical
  let score := fun z => σ * normalizedMotif all wheelRequired mass (2*(r+3)) z
  let q (i : ℕ) := if i < n then wheelScoreBudget r θ (mass i) (D i) (ξ i) (Ymax i) (Δ i) else 0
  have hq0 (i : ℕ) : 0 ≤ q i := by
    by_cases hi : i < n
    · obtain ⟨hm,_,hd,hξ0,hξ1,hY,_,_,_⟩ := hnum i hi
      dsimp [q]
      rw [ite_eq_left hi]
      exact wheelScoreBudget_nonneg hθ hm hd hξ0 hξ1 hY
    · simp [q,hi]
  have hstep (z : TrackingState) (hz : ¬stop z) (hi : z.index < n) (hscore : score z < a)
      (has : (ordinaryChoices T z.graph ∅).Nonempty) :
      (∑ t ∈ ordinaryChoices T z.graph ∅, Real.exp (θ*(score (trackingNext T ∅ z t)-score z))) /
      ((ordinaryChoices T z.graph ∅).card:ℝ) ≤ Real.exp (q z.index) := by
    obtain ⟨hm,hnext,hD,hξ0,hξ1,hY,hfit,hJ,hθJ⟩ := hnum z.index hi
    obtain ⟨hg,hmass,hno,hpool,hYactual,hCount⟩ := hState z hz hi hscore
    let b : ℕ := 2*(r+3)
    let Y := ((motifLive all wheelRequired z.graph).card : ℝ)
    let m := mass z.index
    let e := motifRelativeHazardError m (D z.index) (ξ z.index) b
    let c := (3/m)*((b:ℝ)*(1+ξ z.index)/(1-ξ z.index))
    let J := wheelLossCap r (Δ z.index)
    have has' : (liveProposals T z.graph).Nonempty := ordinary_choices_empty_eq_live T _ ▸ has
    have hdCount e he := (hCount e he).1
    have hdHi e he := (hCount e he).2
    have hFit : (b:ℝ) ≤ (1-ξ z.index)*D z.index := by exact hfit
    have hsize (p : WheelEmbedding N r hub) (_ : p ∈ motifLive all wheelRequired z.graph) :
        (wheelRequired p).card = b := wheelRequired_card p
    have hg' : z.graph.toFinset.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp
      (by rw [← hmass]; linarith : (0:ℝ) < z.graph.toFinset.card))
    have hm' : 3 < (z.graph.toFinset.card : ℝ) := hmass ▸ hm
    have hBias := actual_motif_bias all wheelRequired T z.graph hm' has' b hD hξ0 hξ1
      hFit hsize hdCount
    rw [← hmass, ← ordinary_choices_empty_eq_live T z.graph] at hBias
    have hDrift := (actual_motifDrift_guards all wheelRequired T z.graph hg' has' b hD hξ0 hξ1
      hFit hsize hdCount).2
    rw [← hmass, ← ordinary_choices_empty_eq_live T z.graph] at hDrift
    have hPool' (t : Offer) (ht : Eligible z.graph t) : t ∈ liveProposals T z.graph :=
      Finset.mem_filter.mpr ⟨hpool t ht,ht⟩
    have hLoss (t : Offer) (_ : t ∈ ordinaryChoices T z.graph ∅) :
        (motifLoss all wheelRequired z.graph t : ℝ) ≤ J := by
      have h := wheel_actual_step_max_loss z.graph (liveProposals T z.graph) hPool' hno hdHi all t
      dsimp [J,wheelLossCap]
      exact_mod_cast h
    have hθσ : |θ*σ| = θ := by rw [abs_mul,abs_of_nonneg hθ,hσ,mul_one]
    have hqpos : 0 < (m-3)^b := pow_pos (sub_pos.mpr hm) _
    have h0 : 0 ≤ e := by
      have hm0 : 0 < m := by change 3 < m at hm; linarith
      have hξ : 0 < 1-ξ z.index := sub_pos.mpr hξ1
      unfold e motifRelativeHazardError
      positivity
    have h1 : 0 ≤ c := by
      have hm0 : 0 < m := by change 3 < m at hm; linarith
      have hξ : 0 < 1-ξ z.index := sub_pos.mpr hξ1
      unfold c
      positivity
    have hBias' : |Y*(1-((m-3)/m)^b)-motifDrift all wheelRequired z.graph
        (ordinaryChoices T z.graph ∅)| ≤ Ymax z.index*e :=
      hBias.trans (mul_le_mul_of_nonneg_right hYactual h0)
    have hDrift' : motifDrift all wheelRequired z.graph (ordinaryChoices T z.graph ∅) ≤
        Ymax z.index*c := by
      exact (show _ ≤ Y*c by simpa [Y,c,m,mul_assoc] using hDrift).trans
        (mul_le_mul_of_nonneg_right hYactual h1)
    have hmgf := motif_mgf_normalized_budget all wheelRequired T z mass b hg hm hnext
      has hJ hLoss (θ*σ) (by rw [hθσ]; exact hθJ) hDrift' hBias'
    have heq : ((θ*σ)/((m-3)^b))^2 = (θ/((m-3)^b))^2 := by
      have hσ' : σ^2 = 1 := by rw [← sq_abs,hσ]; norm_num
      rw [div_pow,mul_pow,hσ',mul_one,div_pow]
    rw [hθσ,heq] at hmgf
    have hE (t : Offer) : θ*(score (trackingNext T ∅ z t)-score z) =
        (θ*σ)*(normalizedMotif all wheelRequired mass b (trackingNext T ∅ z t)-
          normalizedMotif all wheelRequired mass b z) := by unfold score b; ring
    simp_rw [hE]
    simpa [q,hi,m,e,c,J,b,wheelScoreBudget,mul_assoc] using hmgf
  have H := trackingHit_score_budget T ∅ stop score q hq0 θ a hθ n s h0 hstep
  have hSum : (∑ i ∈ Finset.range n,q i) =
      ∑ i ∈ Finset.range n,wheelScoreBudget r θ (mass i) (D i) (ξ i) (Ymax i) (Δ i) :=
    Finset.sum_congr rfl fun i hi => ite_eq_left (Finset.mem_range.mp hi)
  exact hSum ▸ H

end JSP960.BookPrivateCavity

