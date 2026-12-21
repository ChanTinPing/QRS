module

public import ZigzagTaggedEnvelope
@[expose] public section

/-! The centered graph expectation with the actual private tags.
The uniform exponent is the retained envelope of VII (4) and X (1). -/
open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

variable {n b : ℕ}

def taggedEffectiveExponent (R : ER.Edges n) (θ : EdgeField n) (γ : Label n b → ℝ) : ℝ :=
  let z (s : Label n b) := 1-exp (-γ s)
  (-(R.card:ℝ))*log 2 - (∑ s ∈ forcedTags R univ (fun s => inside s.val), γ s) - fairIntensity z -
    (∑ e ∈ R, (θ e/2+fairEdgeIntensity z e)) + (∑ e ∈ ER.pairs n, (θ e+2*fairEdgeIntensity z e)^2)/8

theorem centeredFieldMass_global_error (R : ER.Edges n) (θ : EdgeField n) (legal : R ⊆ ER.pairs n)
    {η : ℝ} (ηsmall : η ≤ 1) (field : ∀ e ∈ ER.pairs n, |θ e| ≤ η) :
    |log (centeredFieldMass R θ) - (-(R.card:ℝ)*log 2-(∑ e ∈ R, θ e)/2+
        (∑ e ∈ ER.pairs n, (θ e)^2)/8)| ≤ (n:ℝ)^2*η^4 + (R.card:ℝ)*η^2/8 := by
  let S := ER.pairs n \ R
  have h := centeredFieldMass_expansion R θ legal (fun e he => (field e (mem_sdiff.mp he).1).trans ηsmall)
  have sp : (∑ e ∈ S, (θ e)^2/8)+(∑ e ∈ R, (θ e)^2/8) = (∑ e ∈ ER.pairs n, (θ e)^2)/8 := by
    rw [sum_sdiff (f:=fun e => (θ e)^2/8) legal,← sum_div]
  rw [← sp,← add_assoc,sub_add_eq_sub_sub]
  refine (abs_sub_le _ 0 _).trans ?_
  rw [sub_zero,zero_sub,abs_neg,abs_of_nonneg (show 0 ≤ ∑ e ∈ R, (θ e)^2/8 from
    sum_nonneg fun _ _ => by positivity)]
  have Qerr : (∑ e ∈ S, (θ e)^4) ≤ (n:ℝ)^2*η^4 := by
    have sc : (S.card:ℝ) ≤ (n:ℝ)^2 := by
      have H : S.card ≤ n^2 := by simpa [Fintype.card_prod,pow_two] using card_le_univ S
      exact_mod_cast H
    refine (sum_le_sum (g:=fun _ => η^4) (fun e he => ?_)).trans ?_
    · have xx : (θ e)^4 = |θ e|^4 := by rw [show (4:ℕ)=2*2 by norm_num,pow_mul,pow_mul,sq_abs]
      rw [xx]
      exact pow_le_pow_left₀ (abs_nonneg _) (field e (mem_sdiff.mp he).1) _
    · rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right sc (by positivity)
  have Ferr : (∑ e ∈ R, (θ e)^2/8) ≤ (R.card:ℝ)*η^2/8 := by
    rw [← sum_div]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    refine (sum_le_sum (g:=fun _ => η^2) (fun e he => ?_)).trans_eq ?_
    · rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (field e (legal he)) _
    · rw [sum_const,nsmul_eq_mul]
  exact add_le_add (h.trans Qerr) Ferr

set_option maxHeartbeats 650000 in
theorem taggedEnvelope_formula_window {u b : ℕ → ℕ} {a p : ℝ} (h : Peak u b a) {zmax ηmax : ℕ → ℝ}
    (hz : OrderAt u zmax p) (hη : OrderAt u ηmax (-1)) (pneg : p < 0) (phase : a+p < 6/5)
    (close : a+2*p < 1) (triple : 2*a+3*p < 2) {C : ℝ} (cp : 0 < C) {ε : ℝ} (ep : 0 < ε) :
    ∀ᶠ i in atTop, ∀ (R : ER.Edges (u i)), R ⊆ ER.pairs (u i) → (R.card:ℝ) ≤ C*(u i)*(b i) →
      ∀ D : ℕ, (D:ℝ) ≤ C*(b i) → (∀ v, forcedDegree R v ≤ D) →
      ∀ (θ : EdgeField (u i)) (γ : Label (u i) (b i) → ℝ),
        (∀ e ∈ ER.pairs (u i), |θ e| ≤ ηmax i) →
        (∀ s, 0 ≤ γ s ∧ 1-exp (-γ s) ≤ zmax i) →
        |log (taggedEnvelopeMass R θ γ)-taggedEffectiveExponent R θ γ| ≤ ε ∧
          taggedGraphMass R θ univ γ ≤ taggedEnvelopeMass R θ γ := by
  let W (x : ℝ) (hx : 0 < x) := OrderAt.fixed h.large hx
  let X := OrderAt.base h.large
  have e₃ : 0 < ε/3 := by positivity
  have hA := ((X.nat 2).mul (hη.nat 4)).zero h.large (by norm_num)
  have hB := ((W (C/8) (by positivity)).mul ((X.mul h.small).mul (hη.nat 2))).zero h.large (by norm_num)
  have eSmall := hη.smaller (W 1 zero_lt_one) h.large (by norm_num)
  filter_upwards [taggedRetained_avoidance_formula h hz hη pneg phase close triple cp e₃,
    h.big.eventually (eventually_ge_atTop (3:ℝ)),eSmall,hA.eventually (gt_mem_nhds e₃),
    hB.eventually (gt_mem_nhds e₃)] with i win b3 hm h₁ h₂ R legal cap D ds deg θ γ field g
  let z (s : Label (u i) (b i)) := 1-exp (-γ s)
  have nn (s : Label (u i) (b i)) : 0 ≤ γ s := (g s).1
  have zn (s : Label (u i) (b i)) : 0 ≤ z s := sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr (nn s)))
  have zs (s : Label (u i) (b i)) : z s < 1 := sub_lt_self _ (exp_pos _)
  have ha := win R legal cap D ds deg θ z field (fun s => ⟨zn s,(g s).2,zs s⟩)
  have he := centeredFieldMass_global_error R θ legal hm.le field
  have rb : (R.card:ℝ)*(ηmax i)^2/8 ≤ ε/3 := by
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right cap (sq_nonneg _)) (by norm_num)).trans ?_
    refine (le_of_eq ?_).trans h₂.le
    ring
  refine ⟨?_,taggedEnvelopeMass_le R θ γ nn (by exact_mod_cast b3)⟩
  rw [taggedEnvelopeMass_log R θ γ nn]
  let A := -(R.card:ℝ)*log 2-(∑ e ∈ R, θ e)/2+(∑ e ∈ ER.pairs (u i), (θ e)^2)/8
  let B := -fairIntensity z+(∑ e ∈ ER.pairs (u i), θ e*fairEdgeIntensity z e)/2-
      (∑ e ∈ R, fairEdgeIntensity z e)+(∑ e ∈ ER.pairs (u i), (fairEdgeIntensity z e)^2)/2
  let L := log (oddsProbability (taggedCube R) (taggedCubeOdds θ z)
    (cubeAvoid (fun t => taggedCubeSupport R {t}) (univ.filter (retained R))))
  have e : taggedEffectiveExponent R θ γ =
      -(∑ s ∈ forcedTags R univ (fun s => inside s.val), γ s)+A+B := by
    unfold taggedEffectiveExponent A B
    change -(R.card:ℝ)*log 2 - (∑ s ∈ forcedTags R univ (fun s => inside s.val), γ s) - fairIntensity z -
      (∑ e ∈ R, (θ e/2+fairEdgeIntensity z e)) + (∑ e ∈ ER.pairs (u i), (θ e+2*fairEdgeIntensity z e)^2)/8 = _
    have w (e : Fin (u i) × Fin (u i)) : (θ e+2*fairEdgeIntensity z e)^2 =
        (θ e)^2+4*(θ e*fairEdgeIntensity z e)+4*(fairEdgeIntensity z e)^2 := by ring
    simp_rw [w,sum_add_distrib,← mul_sum,← sum_div]
    ring
  rw [e]
  change |-(∑ s ∈ forcedTags R univ (fun s => inside s.val), γ s)+log (centeredFieldMass R θ)+L -
    (-(∑ s ∈ forcedTags R univ (fun s => inside s.val), γ s)+A+B)| ≤ ε
  rw [show -(∑ s ∈ forcedTags R univ (fun s => inside s.val), γ s)+log (centeredFieldMass R θ)+L -
    (-(∑ s ∈ forcedTags R univ (fun s => inside s.val), γ s)+A+B) =
      (log (centeredFieldMass R θ)-A)+(L-B) by ring]
  change |log (centeredFieldMass R θ)-A| ≤ _ at he
  change |L-B| ≤ ε/3 at ha
  exact (abs_add_le ..).trans (by linarith only [he,ha,h₁.le,rb])

end Response.Zigzag.Replica.FibreRepair
