module

public import RemovalTerminalLawEarlyTrackingBFLOuterMGF
@[expose] public section

namespace JSP960.RemovalTerminalLaw
open TerminalInvariants RemovalProcess
open scoped BigOperators

set_option maxHeartbeats 1000000 in
theorem rootedExtension_normalized_step_mgf {I : Type*} (R : Finset I) (S : I→Finset Edge)
    (T : Finset Offer) (g : Graph) (F : Finset Edge)
    (hA : (ordinaryChoices T g F).Nonempty) (s s' J B θ σ : ℝ)
    (hs' : 0<s') (hJ : 0<J) (hθ : 0≤θ) (hσ : |σ|=1) (hsmall : θ*J≤s')
    (hjump : ∀ u∈ordinaryChoices T g F,
      let L := ((liveRootedExtensions R S g).card:ℝ)-
        ((liveRootedExtensions R S (removeOffer g u)).card:ℝ)
      0≤L ∧ L≤J)
    (hbias :
      let A := ordinaryChoices T g F
      let W := ((liveRootedExtensions R S g).card:ℝ)
      let d := (∑ u ∈ A,(W-((liveRootedExtensions R S (removeOffer g u)).card:ℝ)))/(A.card:ℝ)
      |(W-d)/s'-W/s|≤B) :
    let A := ordinaryChoices T g F
    let W := ((liveRootedExtensions R S g).card:ℝ)
    let d := (∑ u ∈ A,(W-((liveRootedExtensions R S (removeOffer g u)).card:ℝ)))/(A.card:ℝ)
    (∑ u ∈ A, Real.exp (θ*σ*(((liveRootedExtensions R S (removeOffer g u)).card:ℝ)/s'-W/s)))
      /(A.card:ℝ) ≤ Real.exp (θ*B+θ^2*J*d/s'^2) := by
  let A := ordinaryChoices T g F
  let W := ((liveRootedExtensions R S g).card:ℝ)
  let X := fun u => W-((liveRootedExtensions R S (removeOffer g u)).card:ℝ)
  let d := (∑ u ∈ A,X u)/(A.card:ℝ)
  let b := (W-d)/s'-W/s
  let v := -θ*σ/s'
  have hv : |v*J|≤1 := by
    change |(-θ*σ/s')*J|≤1
    rw [abs_mul,abs_div,abs_mul,abs_neg,abs_of_nonneg hθ,hσ,mul_one,abs_of_pos hs',abs_of_pos hJ,
      div_mul_eq_mul_div]
    apply (div_le_iff₀ hs').mpr
    simpa using hsmall
  have hmgf := bounded_average_mgf_small_jump A hA X J hJ hjump v hv
  have hσb : σ*b≤B := by
    have H := le_abs_self (σ*b)
    rw [abs_mul,hσ,one_mul] at H
    have hb : |b|≤B := by simpa only [b,d,A,X,W] using hbias
    exact H.trans hb
  change (∑ u ∈ A, Real.exp (θ*σ*(((liveRootedExtensions R S (removeOffer g u)).card:ℝ)/s'-W/s)))
    /(A.card:ℝ) ≤ Real.exp (θ*B+θ^2*J*d/s'^2)
  have hfact : (∑ u ∈ A, Real.exp (θ*σ*(((liveRootedExtensions R S (removeOffer g u)).card:ℝ)/s'-W/s)))
      /(A.card:ℝ) = Real.exp (θ*σ*b) *
        ((∑ u ∈ A, Real.exp (v*(X u-d)))/(A.card:ℝ)) := by
    rw [←mul_div_assoc,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro u _
    rw [←Real.exp_add]
    congr 1
    dsimp [b,v,X]
    ring
  rw [hfact]
  apply (mul_le_mul_of_nonneg_left hmgf (Real.exp_nonneg _)).trans
  rw [←Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hσσ : σ^2=1 := by rw [←sq_abs,hσ]; norm_num
  have hvv : v^2=θ^2/s'^2 := by
    dsimp [v]
    rw [div_pow,mul_pow,neg_sq,hσσ,mul_one]
  rw [hvv]
  have hh := mul_le_mul_of_nonneg_left hσb hθ
  calc
    θ*σ*b+J*(θ^2/s'^2)*d = θ*(σ*b)+θ^2*J*d/s'^2 := by ring
    _ ≤ _ := add_le_add_left hh _

noncomputable def rootedExtCount {I : Type*} (R : Finset I) (S : I→Finset Edge)
    (g : Graph) : ℝ := (liveRootedExtensions R S g).card

noncomputable def rootedExtLoss {I : Type*} (R : Finset I) (S : I→Finset Edge)
    (g : Graph) (u : Offer) : ℝ :=
  rootedExtCount R S g-rootedExtCount R S (removeOffer g u)

noncomputable def rootedExtLossMean {I : Type*} (R : Finset I) (S : I→Finset Edge)
    (T : Finset Offer) (F : Finset Edge) (g : Graph) : ℝ :=
  (∑ u ∈ ordinaryChoices T g F,rootedExtLoss R S g u)/
    ((ordinaryChoices T g F).card:ℝ)

set_option maxHeartbeats 900000 in
/-- Finite hitting bound on the actual accepted-triangle chain. Positive
scale, jump, drift, and loss budgets are separately visible. No number of
steps is hidden, and the event includes the crossing move itself. -/
theorem rootedExtension_normalized_hit {I : Type*} (R : Finset I) (S : I→Finset Edge)
    (T : Finset Offer) (F : Finset Edge) (stop : TrackingState→Prop)
    (scale J B D : ℕ→ℝ) (θ σ a : ℝ) (n : ℕ) (s : TrackingState)
    (h0 : s.index=0) (hθ : 0≤θ) (hσ : |σ|=1)
    (hS : ∀ i,0<scale i) (hJ : ∀ i,0<J i)
    (hB : ∀ i,0≤B i) (hD : ∀ i,0≤D i)
    (hsmall : ∀ i<n,θ*J i≤scale (i+1)) 
    (hg : ∀ z,¬stop z → z.index<n →
      σ*rootedExtCount R S z.graph/scale z.index<a →
      (ordinaryChoices T z.graph F).Nonempty →
      (∀ u∈ordinaryChoices T z.graph F,0≤rootedExtLoss R S z.graph u ∧
        rootedExtLoss R S z.graph u≤J z.index) ∧
      rootedExtLossMean R S T F z.graph≤D z.index ∧
      |(rootedExtCount R S z.graph-rootedExtLossMean R S T F z.graph)/scale (z.index+1)
        -rootedExtCount R S z.graph/scale z.index|≤B z.index) :
    let score := fun z : TrackingState => σ*rootedExtCount R S z.graph/scale z.index
    let q := fun i => θ*B i+θ^2*J i*D i/(scale (i+1))^2
    trackingHit T F (fun z => stop z ∨ n≤z.index)
      (fun z => z.index≤n ∧ a≤score z) n s ≤ Real.exp (-θ*(a-score s)+∑ i ∈ Finset.range n,q i) := by
  dsimp only
  let score := fun z : TrackingState => σ*rootedExtCount R S z.graph/scale z.index
  let q := fun i => θ*B i+θ^2*J i*D i/(scale (i+1))^2
  have hnq (i : ℕ) : 0≤q i := by
    have h₁ := hB i
    have h₂ := (hJ i).le
    have h₃ := hD i
    dsimp [q]
    positivity
  apply trackingHit_score_budget T F stop score q hnq θ a hθ n s h0
  intro z hz hi hs ha
  obtain ⟨hj,hd,hb⟩ := hg z hz hi hs ha
  have H := rootedExtension_normalized_step_mgf R S T z.graph F ha (scale z.index)
    (scale (z.index+1)) (J z.index) (B z.index) θ σ (hS _) (hJ _) hθ hσ
    (hsmall z.index hi) hj hb
  have H' : (∑ u ∈ ordinaryChoices T z.graph F,
      Real.exp (θ*(score (trackingNext T F z u)-score z))) / ((ordinaryChoices T z.graph F).card:ℝ)
        ≤ Real.exp (θ*B z.index+θ^2*J z.index*rootedExtLossMean R S T F z.graph/(scale (z.index+1))^2) := by
    refine le_trans (le_of_eq ?_) H
    congr 1
    apply Finset.sum_congr rfl
    intro u _
    congr 1
    dsimp [score,rootedExtCount,trackingNext]
    ring
  apply H'.trans
  apply Real.exp_le_exp.mpr
  dsimp [q]
  apply add_le_add_right
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hd
    (mul_nonneg (sq_nonneg θ) (hJ _).le)) (sq_nonneg _)

theorem bflOuter_loss_of_pin_bound (s : LadderState) (hsg : LadderGood s)
    (y N : ℕ) (rho : ℕ→Fin N) (g : Graph) (hnd : g.Nodup) (u : Offer) (P : ℝ)
    (hP : 0≤P) (hpin : ∀ ed∈bflOuterEdges s y,∀ target∈offerEdges u,
      ((bflOuterPinnedCopies s y N rho g ed target).card:ℝ)≤P) :
    let R := bflOuterEmbeddingRoster s y N rho
    let S := bflOuterTestEdges s y (N:=N)
    0≤rootedExtLoss R S g u ∧ rootedExtLoss R S g u≤3*(bflOuterEdges s y).card*P := by
  let R := bflOuterEmbeddingRoster s y N rho
  let S := bflOuterTestEdges s y (N:=N)
  let K := ((bflOuterEdges s y).card:ℝ)*P
  have hK : 0≤K := by dsimp [K]; positivity
  have hi (target : Edge) (h : target∈offerEdges u) : (rootedIncidence R S g target:ℝ)≤K := by
    rw [show rootedIncidence R S g target =
      ∑ ed∈bflOuterEdges s y,(bflOuterPinnedCopies s y N rho g ed target).card from
      bflOuter_incidence_eq_pin_sum s hsg y N rho g target,Nat.cast_sum]
    calc
      _ ≤ ∑ _ed∈bflOuterEdges s y,P := Finset.sum_le_sum fun ed hed => hpin ed hed target h
      _ = K := by rw [Finset.sum_const,nsmul_eq_mul]
  have H := rootedExtension_jump_bound R S g hnd u
  dsimp only at H
  have hKexpr : 3*((bflOuterEdges s y).card:ℝ)*P=3*K := by dsimp [K]; ring
  dsimp only
  rw [hKexpr]
  change 0≤rootedExtLoss R S g u ∧ rootedExtLoss R S g u≤3*K
  have Hlow : 0≤rootedExtLoss R S g u := H.1
  refine ⟨Hlow,?_⟩
  have H2 : (rootedExtLoss R S g u)^2≤3*(∑ e∈offerEdges u,(rootedIncidence R S g e:ℝ)^2) := H.2
  have HS : (∑ e∈offerEdges u,(rootedIncidence R S g e:ℝ)^2)≤3*K^2 := by
    calc
      _ ≤ ∑ _e∈offerEdges u,K^2 := Finset.sum_le_sum fun e he =>
        pow_le_pow_left₀ (Nat.cast_nonneg _) (hi e he) _
      _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,card_offerEdges]; norm_num
  have Hj := H2.trans (mul_le_mul_of_nonneg_left HS (show (0:ℝ)≤3 by norm_num))
  by_contra! hh
  nlinarith [mul_pos (sub_pos.mpr hh) (add_pos_of_pos_of_nonneg (lt_of_le_of_lt (by positivity : 0≤3*K) hh) (by positivity : 0≤3*K))]

end JSP960.RemovalTerminalLaw
