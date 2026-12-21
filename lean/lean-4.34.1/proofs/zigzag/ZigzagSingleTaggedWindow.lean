module

public import ZigzagSingleOmittedTags
public import ZigzagTaggedLawFormula
public import ZigzagHighGraphPairWindow
@[expose] public section

/-! The signed-field tagged graph mean of a single proper placement
has both the upper and lower exponent from VII (4). -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

open Residue

private theorem placementTerm_two_self_le {x b : ℕ} (xp : 0 < x)
    (room : (x:ℝ)/2 ≤ ((x-b:ℕ):ℝ)) : placementTerm x b b 2 ≤ 8*(b:ℝ)^3/x := by
  have d : 0 < ((x-b:ℕ):ℝ) := by linarith [show 0 < (x:ℝ) by exact_mod_cast xp]
  have inv : 1/((x-b:ℕ):ℝ) ≤ 2/(x:ℝ) := by
    apply (div_le_div_iff₀ d (by positivity)).mpr
    linarith
  have cb : (b.choose 2:ℝ) ≤ (b:ℝ)^2 := by exact_mod_cast Nat.choose_le_pow b 2
  have c : ((b-1:ℕ):ℝ) ≤ b := by exact_mod_cast Nat.sub_le b 1
  unfold placementTerm
  norm_num only [Nat.reduceSub,Nat.descFactorial_one,show (2:ℕ).choose 2 = 1 from rfl,pow_one]
  calc
    _ ≤ (b:ℝ)^2*x*b*2*(2/x)^2 := by gcongr
    _ = _ := by field_simp; ring

private theorem placementTerm_intermediate_self_le {x b : ℕ} (xp : 0 < x) (hb : 4 ≤ b)
    (room : (x:ℝ)/2 ≤ ((x-b:ℕ):ℝ)) (sq : 2*(b:ℝ)^2 ≤ ((x-b:ℕ):ℝ))
    (boost : ((x-b:ℕ):ℝ)*((b+1:ℕ):ℝ) ≤ (2:ℝ)^(b-6)) :
    (∑ j ∈ Ico 3 b, placementTerm x b b j) ≤
      64*(b:ℝ)^6/(x:ℝ)^2+2*(b:ℝ)^2*x/expected x (b-1) := by
  have xn : 0 < (x:ℝ) := by exact_mod_cast xp
  have bp : 0 < (b:ℝ) := by exact_mod_cast (show 0 < b by omega)
  let C := 64*(b:ℝ)^4/x+2*(x:ℝ)^2/expected x (b-1)
  have Cn : 0 ≤ C := by unfold C expected; positivity
  have e (j : ℕ) (hj : j ∈ Ico 3 b) : placementTerm x b b j ≤ (b:ℝ)/x*C := by
    have h := scaledPlacementTerm_intermediate_le xp hb room sq boost (mem_Ico.mp hj).1 (mem_Ico.mp hj).2
    have e := mul_le_mul_of_nonneg_left h (show 0 ≤ (b:ℝ)/x by positivity)
    unfold scaledPlacementTerm at e
    have eq : (b:ℝ)/x*((x:ℝ)/b*placementTerm x b b j) = placementTerm x b b j := by
      field_simp [xn.ne',bp.ne']
    rw [eq] at e
    exact e
  refine (sum_le_sum e).trans ?_
  rw [sum_const,nsmul_eq_mul]
  have c : ((Ico 3 b).card:ℝ) ≤ b := by
    rw [Nat.card_Ico]
    exact_mod_cast Nat.sub_le b 3
  exact (mul_le_mul_of_nonneg_right c (by positivity)).trans_eq (by unfold C; field_simp [xn.ne'])

set_option maxHeartbeats 1000000 in
theorem single_omittedTags_window {x b : ℕ → ℕ} {zmax ηmax : ℕ → ℝ} {a p : ℝ}
    (h : Peak x b a) (hz : OrderAt x zmax p) (hη : OrderAt x ηmax (-1)) (ha : 6/5 < a)
    (phase : a+p < 6/5) {ε : ℝ} (ep : 0 < ε) :
    ∀ᶠ i in atTop, ∀ (P : Finset (Block (x i))), (P : Set (Block (x i))).PairwiseDisjoint id →
      (∀ D ∈ P, D.card ≤ b i) → ∀ (θ : EdgeField (x i)) (γ : Label (x i) (b i) → ℝ),
      (∀ e ∈ ER.pairs (x i), |θ e| ≤ ηmax i) →
      (∀ s, 0 ≤ γ s ∧ 1-exp (-γ s) ≤ zmax i) → omittedTagIntensity (internal P) θ γ ≤ ε := by
  let X := OrderAt.base h.large
  let W (c : ℝ) (p : 0 < c) := OrderAt.fixed h.large p
  let chargeScale i := (x i:ℝ)^(3/5:ℝ)
  have hchargeScale : OrderAt x chargeScale (3/5) := by simpa only [chargeScale,mul_one] using X.power (3/5)
  let A i := chargeScale i*(8*(b i:ℝ)^3/(x i:ℝ))
  let B i := chargeScale i^2*(64*(b i:ℝ)^6/(x i:ℝ)^2)
  let C i := chargeScale i^2*(2*(b i:ℝ)^2*x i/expected (x i) (b i-1))
  have OA : OrderAt x A (3/5-1) := by
    simpa only [A,mul_zero,zero_add,zero_sub,sub_eq_add_neg] using hchargeScale.mul (((W 8 (by norm_num)).mul (h.small.nat 3)).div X)
  have OB : OrderAt x B (-4/5) := by
    convert (hchargeScale.nat 2).mul (((W 64 (by norm_num)).mul (h.small.nat 6)).div (X.nat 2)) using 1; norm_num [B]
  have OC : OrderAt x C (6/5-a) := by
    convert (hchargeScale.nat 2).mul ((((W 2 (by norm_num)).mul (h.small.nat 2)).mul X).div (peak_expected_previous h)) using 1
    norm_num [C]
    ring
  have e₁ := OA.smaller (W (1/3) (by norm_num)) h.large (by norm_num)
  have e₂ := OB.smaller (W (1/3) (by norm_num)) h.large (by norm_num)
  have e₃ := OC.smaller (W (1/3) (by norm_num)) h.large (by linarith)
  have chargeScalel := (W 1 zero_lt_one).smaller hchargeScale h.large (by norm_num)
  have ηs := (hη.mul (h.small.nat 2)).smaller (W 1 zero_lt_one) h.large (by norm_num)
  have budget := (((W (exp 2) (exp_pos _)).mul hz).mul h.amount).div (hchargeScale.nat 2)
  have ez := budget.smaller (W ε ep) h.large (by norm_num; linarith)
  filter_upwards [peak_geometry h,chargeScalel,hη.pos,hz.pos,ηs,e₁,e₂,e₃,ez] with i hg chargeScalei ηi zi ηs e₁ e₂ e₃ ez P dis cap θ γ field tag
  obtain ⟨xp,hb,hlt,room,sq,boost⟩ := hg
  have ob : ηmax i*((b i).choose 2:ℝ) ≤ 1 := by
    have e : ((b i).choose 2:ℝ) ≤ (b i:ℝ)^2 := by exact_mod_cast Nat.choose_le_pow (b i) 2
    exact (mul_le_mul_of_nonneg_left e ηi.le).trans ηs.le
  have e := single_omittedTags_le (by omega : 3 ≤ b i) hlt P dis cap θ γ chargeScalei.le ηi.le ob field tag zi.le
  refine e.trans ?_
  have bound : chargeScale i*placementTerm (x i) (b i) (b i) 2+
      chargeScale i^2*(∑ j ∈ Ico 3 (b i), placementTerm (x i) (b i) (b i) j) ≤ 1 := by
    have small := mul_le_mul_of_nonneg_left (placementTerm_two_self_le xp room) (show 0 ≤ chargeScale i from zero_le_one.trans chargeScalei.le)
    have other := mul_le_mul_of_nonneg_left (placementTerm_intermediate_self_le xp hb room sq boost) (sq_nonneg (chargeScale i))
    change chargeScale i*placementTerm (x i) (b i) (b i) 2 ≤ A i at small
    rw [mul_add] at other
    change _ ≤ B i+C i at other
    linarith only [small,other,e₁,e₂,e₃]
  have q := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (exp_le_exp.mpr bound) (sq_nonneg (chargeScale i)))
    (show 0 ≤ exp 1*zmax i*expected (x i) (b i) by unfold expected; positivity)
  refine q.trans ?_
  change exp 2*zmax i*expected (x i) (b i)/chargeScale i^2 < ε at ez
  refine le_of_eq ?_ |>.trans ez.le
  rw [show (2:ℝ) = 1+1 by norm_num,exp_add]
  ring

set_option maxHeartbeats 950000 in
theorem single_taggedGraphMass_window {x b : ℕ → ℕ} {zmax ηmax : ℕ → ℝ} {a p : ℝ}
    (h : Peak x b a) (hz : OrderAt x zmax p) (hη : OrderAt x ηmax (-1)) (ha : 6/5 < a)
    (pneg : p < 0) (phase : a+p < 6/5) (close : a+2*p < 1) (triple : 2*a+3*p < 2)
    {C : ℝ} (cp : 0 < C) {ε : ℝ} (ep : 0 < ε) :
    ∀ᶠ i in atTop, ∀ (P : Finset (Block (x i))), (P : Set (Block (x i))).PairwiseDisjoint id →
      (∀ D ∈ P, D.card ≤ b i) → (internal P).card ≤ C*(x i)*(b i) →
      ∀ D : ℕ, (D:ℝ) ≤ C*(b i) → (∀ v, forcedDegree (internal P) v ≤ D) →
      ∀ (θ : EdgeField (x i)) (γ : Label (x i) (b i) → ℝ),
        (∀ e ∈ ER.pairs (x i), |θ e| ≤ ηmax i) → (∀ s, 0 ≤ γ s ∧ 1-exp (-γ s) ≤ zmax i) →
        |log (taggedGraphMass (internal P) θ univ γ)-taggedEffectiveExponent (internal P) θ γ| ≤ ε := by
  let r := 1-exp (-ε/2)
  have rp : 0 < r := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  filter_upwards [single_omittedTags_window h hz hη ha (by linarith) rp,
    taggedEnvelope_formula_window h hz hη pneg phase close triple cp (show 0 < ε/2 by positivity),
    peak_geometry h] with i small envelope g P dis cap f D db degree θ γ field tag
  let R := internal P
  let A := taggedEnvelopeMass R θ γ
  let M := taggedGraphMass R θ univ γ
  have hb : 3 ≤ b i := by omega
  have b := (small P dis cap θ γ field tag)
  have a := envelope R (internal_legal P) f D db degree θ γ field tag
  have Ap : 0 < A := taggedEnvelope_positive R θ γ
  have loss := taggedEnvelope_restore R θ γ (fun s => (tag s).1) hb
  have cost := mul_le_mul_of_nonneg_right b Ap.le
  have lower : exp (-ε/2)*A ≤ M := by unfold r at cost; linarith only [loss,cost]
  have Mp : 0 < M := (mul_pos (exp_pos _) Ap).trans_le lower
  have lx := Real.strictMonoOn_log.monotoneOn (show exp (-ε/2)*A ∈ Set.Ioi 0 from mul_pos (exp_pos _) Ap)
    (show M ∈ Set.Ioi 0 from Mp) lower
  rw [log_mul (exp_pos _).ne' Ap.ne',log_exp] at lx
  have ux := Real.strictMonoOn_log.monotoneOn (show M ∈ Set.Ioi 0 from Mp) (show A ∈ Set.Ioi 0 from Ap) a.2
  apply abs_le.mpr
  have q := abs_le.mp a.1
  constructor <;> linarith only [lx,ux,q.1,q.2]

end Response.Zigzag.Replica.FibreRepair
