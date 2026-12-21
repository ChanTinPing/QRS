module

public import BookPrivateCavityWheelCombinatorics
@[expose] public section

namespace JSP960.BookPrivateCavity
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped BigOperators
variable {U : Type*}

noncomputable def normalizedMotif (all : Finset U) (req : U → Finset Edge)
    (mass : ℕ → ℝ) (b : ℕ) (s : TrackingState) : ℝ :=
  ((motifLive all req s.graph).card : ℝ) / (mass s.index)^b

noncomputable def motifPsi (J θ : ℝ) : ℝ := (Real.exp (θ*J)-1)/J-θ

theorem motifPsi_nonneg {J : ℝ} (hJ : 0 < J) (θ : ℝ) : 0 ≤ motifPsi J θ := by
  unfold motifPsi
  have h := Real.add_one_le_exp (θ*J)
  apply sub_nonneg.mpr
  apply (le_div_iff₀ hJ).mpr
  linarith

theorem motif_mgf_normalized_step
    (all : Finset U) (req : U → Finset Edge) (T : Finset Offer) (s : TrackingState)
    (mass : ℕ → ℝ) (b : ℕ) (hg : s.graph.Nodup)
    (hpos : 3 < mass s.index) (hnext : mass (s.index+1) = mass s.index-3)
    (hOs : (ordinaryChoices T s.graph ∅).Nonempty) {J : ℝ} (hJ : 0 < J)
    (hLoss : ∀ a ∈ ordinaryChoices T s.graph ∅, (motifLoss all req s.graph a : ℝ) ≤ J)
    (θ : ℝ) :
    let m := mass s.index
    let q := (m-3)^b
    let Y := ((motifLive all req s.graph).card : ℝ)
    let d := motifDrift all req s.graph (ordinaryChoices T s.graph ∅)
    let decay := 1 - ((m-3)/m)^b
    (∑ a ∈ ordinaryChoices T s.graph ∅,
      Real.exp (θ*(normalizedMotif all req mass b (trackingNext T ∅ s a)-
        normalizedMotif all req mass b s))) /
      ((ordinaryChoices T s.graph ∅).card:ℝ) ≤
      Real.exp (θ*(Y*decay-d)/q + motifPsi J (-θ/q)*d) := by
  dsimp only
  let m := mass s.index
  let q := (m-3)^b
  let Y := ((motifLive all req s.graph).card : ℝ)
  let d := motifDrift all req s.graph (ordinaryChoices T s.graph ∅)
  let decay := 1-((m-3)/m)^b
  have hs (a : Offer) : normalizedMotif all req mass b (trackingNext T ∅ s a) -
      normalizedMotif all req mass b s = (Y*decay-(motifLoss all req s.graph a : ℝ))/q := by
    unfold normalizedMotif
    change ((motifLive all req (removeOffer s.graph a)).card : ℝ) /
      (mass (s.index+1))^b - Y/m^b = _
    rw [hnext]
    exact motifLive_normalized_step all req s.graph hg a b m hpos
  have hθ (a : Offer) :
      θ*(normalizedMotif all req mass b (trackingNext T ∅ s a)-
        normalizedMotif all req mass b s) =
      θ*(Y*decay-d)/q + (-θ/q)*((motifLoss all req s.graph a : ℝ)-d) := by
    rw [hs]
    ring
  simp_rw [hθ,Real.exp_add]
  rw [← Finset.mul_sum,mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
  exact motif_loss_mgf all req s.graph _ hOs hJ hLoss (-θ/q)


theorem motifPsi_small {J θ : ℝ} (hJ : 0 < J) (hθ : |θ| *J ≤ 1) :
    motifPsi J θ ≤ J*θ^2 := by
  have hp : |θ*J/3| ≤ 1/3 := by
    rw [abs_div,abs_mul,abs_of_pos hJ,abs_of_pos (by norm_num : (0:ℝ) < 3)]
    linarith
  have hh := trackedPsi_le_square (θ := θ*J/3) hp
  have hd : motifPsi J θ = (3/J)*trackedPsi (θ*J/3) := by
    rw [motifPsi,trackedPsi,show 3*(θ*J/3) = θ*J by ring]
    field_simp [hJ.ne']

  rw [hd]
  refine (mul_le_mul_of_nonneg_left hh (by positivity)).trans_eq ?_
  field_simp [hJ.ne']


theorem motifDrift_between
    (all : Finset U) (req : U → Finset Edge) (g : Graph) (os : Finset Offer)
    (b : ℕ) (lo hi : ℝ)
    (hsize : ∀ a ∈ motifLive all req g, (req a).card = b)
    (hLo : ∀ e ∈ g.toFinset, lo ≤ ((edgeHitChoices os e).card : ℝ))
    (hHi : ∀ e ∈ g.toFinset, ((edgeHitChoices os e).card : ℝ) ≤ hi) :
    let Y := ((motifLive all req g).card : ℝ)
    Y*(b*lo-b^2)/(os.card:ℝ) ≤ motifDrift all req g os ∧
      motifDrift all req g os ≤ Y*(b*hi)/(os.card:ℝ) := by
  have h := motifLoss_sum_bounds all req g os b lo hi hsize hLo hHi
  exact ⟨div_le_div_of_nonneg_right h.1 (Nat.cast_nonneg _),
    div_le_div_of_nonneg_right h.2 (Nat.cast_nonneg _)⟩

theorem motif_mgf_normalized_budget
    (all : Finset U) (req : U → Finset Edge) (T : Finset Offer) (s : TrackingState)
    (mass : ℕ → ℝ) (b : ℕ) (hg : s.graph.Nodup)
    (hpos : 3 < mass s.index) (hnext : mass (s.index+1) = mass s.index-3)
    (hOs : (ordinaryChoices T s.graph ∅).Nonempty) {J : ℝ} (hJ : 0 < J)
    (hLoss : ∀ a ∈ ordinaryChoices T s.graph ∅, (motifLoss all req s.graph a : ℝ) ≤ J)
    (θ : ℝ) {err driftUpper : ℝ}
    (hθ : |θ| *J ≤ (mass s.index-3)^b)
    (hD : motifDrift all req s.graph (ordinaryChoices T s.graph ∅) ≤ driftUpper)
    (hBias : |((motifLive all req s.graph).card : ℝ) *
      (1-((mass s.index-3)/(mass s.index))^b) -
      motifDrift all req s.graph (ordinaryChoices T s.graph ∅)| ≤ err) :
    (∑ a ∈ ordinaryChoices T s.graph ∅,
      Real.exp (θ*(normalizedMotif all req mass b (trackingNext T ∅ s a)-
        normalizedMotif all req mass b s))) /
      ((ordinaryChoices T s.graph ∅).card:ℝ) ≤
      Real.exp (|θ| *err/(mass s.index-3)^b +
        J*(θ/(mass s.index-3)^b)^2*driftUpper) := by
  let q := (mass s.index-3)^b
  let d := motifDrift all req s.graph (ordinaryChoices T s.graph ∅)
  have hq : 0 < q := by dsimp [q]; exact pow_pos (sub_pos.mpr hpos) _
  have hd : 0 ≤ d := by dsimp [d,motifDrift]; positivity
  have hθ' : |-θ/q| *J ≤ 1 := by
    rw [abs_div,abs_neg,abs_of_pos hq,div_mul_eq_mul_div]
    apply (div_le_iff₀ hq).mpr
    simpa only [one_mul] using hθ
  have hh := motif_mgf_normalized_step all req T s mass b hg hpos hnext hOs hJ hLoss θ
  refine hh.trans (Real.exp_le_exp.mpr ?_)
  dsimp only at hh ⊢
  apply add_le_add
  · apply div_le_div_of_nonneg_right _ hq.le
    calc
      _ ≤ |θ * _| := le_abs_self _
      _ ≤ _ := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hBias (abs_nonneg _)
  · calc
      _ ≤ (J*(-θ/q)^2)*d := mul_le_mul_of_nonneg_right (motifPsi_small hJ hθ') hd
      _ ≤ _ := by
        rw [neg_div,neg_sq]
        exact mul_le_mul_of_nonneg_left hD (mul_nonneg hJ.le (sq_nonneg _))


theorem binomial_decay_bounds (b : ℕ) {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    (b:ℝ)*x-((b:ℝ)^2)*x^2 ≤ 1-(1-x)^b ∧
    1-(1-x)^b ≤ (b:ℝ)*x := by
  induction b with
  | zero => norm_num
  | succ b ih =>
    have hNon : 0 ≤ 1-(1-x)^b := sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr hx') (by linarith))
    have hstep : 1-(1-x)^(b+1) = 1-(1-x)^b + x - x*(1-(1-x)^b) := by
      rw [pow_succ]; ring
    rw [Nat.cast_succ,hstep]
    have h0 := mul_nonneg hx hNon
    have h1 := mul_le_mul_of_nonneg_left ih.2 hx
    constructor
    all_goals nlinarith [ih.1,ih.2, sq_nonneg x,
      mul_nonneg (Nat.cast_nonneg b : (0:ℝ) ≤ (b:ℝ)) (sq_nonneg x)]

theorem live_edgeHit_mass (T : Finset Offer) (g : Graph) :
    (∑ e ∈ g.toFinset, ((edgeHitChoices (liveProposals T g) e).card : ℝ)) =
      3*((liveProposals T g).card : ℝ) := by
  classical
  have h (e : Edge) : edgeHitChoices (liveProposals T g) e = trackingWedges T g e := by
    ext t
    simp [edgeHitChoices, liveProposals,trackingWedges,and_assoc]
  simp_rw [h]
  exact liveProposals_card_via_codegrees T g

theorem actual_motifDrift_guards
    (all : Finset U) (req : U → Finset Edge) (T : Finset Offer) (g : Graph)
    (hg : g.toFinset.Nonempty) (has : (liveProposals T g).Nonempty)
    (b : ℕ) {D ξ : ℝ} (hD : 0 < D) (hξ : 0 ≤ ξ) (hξ1 : ξ < 1)
    (hfit : b ≤ (1-ξ)*D)
    (hsize : ∀ a ∈ motifLive all req g, (req a).card = b)
    (hCount : ∀ e ∈ g.toFinset, |((edgeHitChoices (liveProposals T g) e).card : ℝ)-D| ≤ ξ*D) :
    let m := (g.toFinset.card : ℝ)
    let Y := ((motifLive all req g).card : ℝ)
    let d := motifDrift all req g (liveProposals T g)
    Y * (3/m) * ((b*(1-ξ)*D-b^2)/((1+ξ)*D)) ≤ d ∧
    d ≤ Y * (3/m) * (b*(1+ξ)/(1-ξ)) := by
  let m := (g.toFinset.card : ℝ)
  let Q := ((liveProposals T g).card : ℝ)
  let Y := ((motifLive all req g).card : ℝ)
  let lo := (1-ξ)*D
  let hi := (1+ξ)*D
  have hQ : 0 < Q := Nat.cast_pos.mpr (Finset.card_pos.mpr has)
  have hm : 0 < m := Nat.cast_pos.mpr (Finset.card_pos.mpr hg)
  have hY : 0 ≤ Y := Nat.cast_nonneg _
  have hlo : 0 < lo := mul_pos (sub_pos.mpr hξ1) hD
  have hhi : 0 < hi := mul_pos (by linarith) hD
  have hLo (e : Edge) (he : e ∈ g.toFinset) : lo ≤ ((edgeHitChoices (liveProposals T g) e).card : ℝ) := by
    dsimp [lo]
    linarith [(abs_le.mp (hCount e he)).1]
  have hHi (e : Edge) (he : e ∈ g.toFinset) : ((edgeHitChoices (liveProposals T g) e).card : ℝ) ≤ hi := by
    dsimp [hi]
    linarith [(abs_le.mp (hCount e he)).2]
  have hQbounds : m*lo ≤ 3*Q ∧ 3*Q ≤ m*hi := by
    rw [← live_edgeHit_mass T g]
    dsimp [m]
    constructor
    · rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum hLo
    · rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum hHi
  have hd := motifDrift_between all req g (liveProposals T g) b lo hi hsize hLo hHi
  have hNum : 0 ≤ Y*(b*lo-b^2) := by
    apply mul_nonneg hY
    change (b:ℝ) ≤ lo at hfit
    have h := mul_le_mul_of_nonneg_left hfit (Nat.cast_nonneg b : (0:ℝ) ≤ b)
    nlinarith
  have hLB : Y*(b*lo-b^2)/(m*hi/3) ≤ Y*(b*lo-b^2)/Q :=
    div_le_div_of_nonneg_left hNum hQ (by linarith [hQbounds.2])
  have hUB : Y*(b*hi)/Q ≤ Y*(b*hi)/(m*lo/3) := by
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith [hQbounds.1])
  constructor
  · convert hLB.trans hd.1 using 1
    field_simp [hD.ne',hm.ne',hhi.ne', hi, lo, show 1+ξ ≠ 0 by linarith]
    ring
  · convert hd.2.trans hUB using 1
    field_simp [hD.ne',hm.ne',hlo.ne', hi, lo, show 1-ξ ≠ 0 by linarith]
    ring


noncomputable def motifRelativeHazardError (m D ξ : ℝ) (b : ℕ) : ℝ :=
  let x := 3/m
  (b:ℝ)^2 * x^2 + x*((2*(b:ℝ)*ξ + (b:ℝ)^2/D)/(1-ξ))

theorem actual_motif_bias
    (all : Finset U) (req : U → Finset Edge) (T : Finset Offer) (g : Graph)
    (hm : 3 < (g.toFinset.card : ℝ)) (has : (liveProposals T g).Nonempty)
    (b : ℕ) {D ξ : ℝ} (hD : 0 < D) (hξ : 0 ≤ ξ) (hξ1 : ξ < 1)
    (hfit : b ≤ (1-ξ)*D)
    (hsize : ∀ a ∈ motifLive all req g, (req a).card = b)
    (hCount : ∀ e ∈ g.toFinset, |((edgeHitChoices (liveProposals T g) e).card : ℝ)-D| ≤ ξ*D) :
    let m := (g.toFinset.card : ℝ)
    let Y := ((motifLive all req g).card : ℝ)
    let d := motifDrift all req g (liveProposals T g)
    |Y*(1-((m-3)/m)^b)-d| ≤ Y*motifRelativeHazardError m D ξ b := by
  let m := (g.toFinset.card : ℝ)
  let Y := ((motifLive all req g).card : ℝ)
  let d := motifDrift all req g (liveProposals T g)
  let x := 3/m
  let B := (2*(b:ℝ)*ξ+(b:ℝ)^2/D)/(1-ξ)
  have hm0 : 0 < m := by unfold m; linarith
  have hY : 0 ≤ Y := Nat.cast_nonneg _
  have hx : 0 ≤ x := div_nonneg (by norm_num) hm0.le
  have hx1 : x ≤ 1 := (div_le_one hm0).mpr (by unfold m; linarith)
  have hA := binomial_decay_bounds b hx hx1
  have hg : g.toFinset.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp hm0)
  have hD' := actual_motifDrift_guards all req T g hg has b hD hξ hξ1 hfit hsize hCount
  have hn : 0 < 1-ξ := sub_pos.mpr hξ1
  have hp : 0 < 1+ξ := by linarith
  have hUpper : b*(1+ξ)/(1-ξ) ≤ b+B := by
    unfold B
    apply (div_le_iff₀ hn).mpr
    rw [add_mul,div_mul_cancel₀ _ hn.ne']
    have h : 0 ≤ (b:ℝ)^2 / D := div_nonneg (sq_nonneg _) hD.le
    linarith
  have hLower : b-B ≤ (b*(1-ξ)*D-b^2)/((1+ξ)*D) := by
    have hx' : (2*(b:ℝ)*ξ+(b:ℝ)^2/D)/(1+ξ) ≤ B := by
      unfold B
      exact div_le_div_of_nonneg_left (by positivity) hn (by linarith)
    have hEq : (b*(1-ξ)*D-b^2)/((1+ξ)*D) =
        b - (2*(b:ℝ)*ξ+(b:ℝ)^2/D)/(1+ξ) := by
      field_simp [hp.ne',hD.ne']; ring
    rw [hEq]
    linarith
  have hdl : Y*x*(b-B) ≤ d := (mul_le_mul_of_nonneg_left hLower (mul_nonneg hY hx)).trans hD'.1
  have hdu : d ≤ Y*x*(b+B) := hD'.2.trans (mul_le_mul_of_nonneg_left hUpper (mul_nonneg hY hx))
  have hlow := mul_le_mul_of_nonneg_left hA.1 hY
  have hhigh := mul_le_mul_of_nonneg_left hA.2 hY
  change |Y*(1-((m-3)/m)^b)-d| ≤ Y*((b:ℝ)^2*x^2+x*B)
  rw [show (m-3)/m = 1-x by dsimp [x]; field_simp [hm0.ne']]
  have hb : 0 ≤ Y*((b:ℝ)^2*x^2) := by positivity
  apply abs_le.mpr
  constructor <;> linarith

end JSP960.BookPrivateCavity

