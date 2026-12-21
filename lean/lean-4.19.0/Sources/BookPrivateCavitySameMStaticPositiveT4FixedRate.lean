module

public import BookPrivateCavitySameMStaticPositiveT4BetaRate
public import BookPrivateCavitySameMStaticPositiveT4LowerNormalized
public import CriticalQueryTrueResidualForestT4SixPower
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM
open Finset Filter
open JSP960.BookPrivateCavity JSP960.BookJointSurvival.Timeline JSP960.BookJointSurvival JSP960.BookSingleSurvival
open JSP960.RemovalProcess JSP960.TerminalInvariants
open IntegerCut OffPathEnvelope
open scoped Classical Topology
noncomputable section

def t4FixedRateA : ℝ := canonicalBFLGamma/2
def t4FixedRateT (n : ℕ) : ℝ := (n:ℝ)^(-t4FixedRateA/4)
def t4FixedRateK (k v : ℕ) : ℝ :=
  3*((k:ℝ)^2*(3^k+2*t4CutErrorConstant v*3^k))

theorem t4_rate_constants :
    0<t4FixedRateA ∧ t4FixedRateA<canonicalBFLGamma ∧ t4FixedRateA≤2*sharedCutEta := by
  norm_num [t4FixedRateA,canonicalBFLGamma,canonicalBFLM,sharedCutEta]

theorem t4_fixed_rate_budget (k v : ℕ) (hk : k≤6) :
    ∀ᶠ n : ℕ in atTop, let t := t4FixedRateT n; let a:=t4FixedRateA; let q:ℝ:=k+1
    0≤t ∧ t≤1 ∧ t4CutS a q k n≤1+2*t ∧
    (0≤t4CutError a q k v n/(t4CutBase n)^k ∧
     t4CutError a q k v n/(t4CutBase n)^k≤t4FixedRateK k v*t) ∧
    (0≤5*(n:ℝ)^(-q)/(t4CutP n)^k ∧ 5*(n:ℝ)^(-q)/(t4CutP n)^k≤5*3^k*t) ∧
    5*(n:ℝ)^(-q)/(t4CutBase n)^k≤5*3^k*t := by
  let a := t4FixedRateA
  let q : ℝ := (k:ℝ)+1
  have hq : 0≤q := by unfold q; positivity
  have hSp := t4_cut_spread_power_upper t4_rate_constants.1 t4_rate_constants.2.2 q hq k
  have hErr := t4_cut_errors_pointwise_rate a q k v
  filter_upwards [hSp,hErr,eventually_ge_atTop (1:ℕ)] with n hSp hErr hn
  let t := t4FixedRateT n
  let S := t4CutS a q k n
  let K := (k:ℝ)^2*(3^k+2*t4CutErrorConstant v*3^k)
  have hkR : (k:ℝ)≤6 := by exact_mod_cast hk
  have hk0 : 0≤(k:ℝ) := by positivity
  have hn1 : 1≤(n:ℝ) := by exact_mod_cast hn
  have ht0 : 0≤t := by unfold t t4FixedRateT; positivity
  have ht1 : t≤1 := Real.rpow_le_one_of_one_le_of_nonpos hn1 (by linarith [t4_rate_constants.1])
  have hs : S≤1+2*t := hSp.trans (add_le_add_left (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith [t4_rate_constants.1] : -t4FixedRateA/2≤ -t4FixedRateA/4)) (by norm_num)) 1)
  have hs3 : S≤3 := by linarith only [hs,ht1]
  have htR : (n:ℝ)^(-q+sharedCutEta*(k:ℝ))≤t := by
    apply Real.rpow_le_rpow_of_exponent_le hn1
    unfold q t4FixedRateA canonicalBFLGamma canonicalBFLM sharedCutEta
    norm_num
    linarith
  have htR' : (n:ℝ)^(((k:ℝ)+55)*sharedCutEta-1/2)≤t := by
    apply Real.rpow_le_rpow_of_exponent_le hn1
    unfold t4FixedRateA canonicalBFLGamma canonicalBFLM sharedCutEta
    norm_num
    linarith
  have htRho : (n:ℝ)^(-q+(k:ℝ))≤t := by
    apply Real.rpow_le_rpow_of_exponent_le hn1
    unfold q t4FixedRateA canonicalBFLGamma canonicalBFLM
    norm_num
  have hS0 : 0≤S := Real.exp_nonneg _
  have hER : t4CutError a q k v n/(t4CutBase n)^k≤3*K*t := by
    have hC : 0≤2*t4CutErrorConstant v*3^k := by unfold t4CutErrorConstant; positivity
    refine hErr.2.1.trans ?_
    have he := add_le_add (mul_le_mul_of_nonneg_left htR (show (0:ℝ)≤3^k by positivity))
      (mul_le_mul_of_nonneg_left htR' hC)
    have hh := mul_le_mul_of_nonneg_right he hS0
    have hh' := (mul_le_mul_of_nonneg_left hh (show (0:ℝ)≤(k:ℝ)^2 by positivity)).trans_eq
      (by unfold K; ring : (k:ℝ)^2*((3^k*t+2*t4CutErrorConstant v*3^k*t)*S)=K*t*S)
    exact hh'.trans ((mul_le_mul_of_nonneg_left hs3 (by unfold K t4CutErrorConstant; positivity)).trans_eq (by ring))
  dsimp only
  exact ⟨ht0,ht1,hs,⟨hErr.1,hER⟩,⟨hErr.2.2.2.2.1,hErr.2.2.2.2.2.trans
    (mul_le_mul_of_nonneg_left htRho (by positivity))⟩,
    hErr.2.2.2.1.trans (mul_le_mul_of_nonneg_left htRho (by positivity))⟩
theorem t4_rate_pow_upper (k : ℕ) {t : ℝ} (ht0 : 0≤t) (ht1 : t≤1) :
    (1+3*t)^k≤1+((4:ℝ)^k-1)*t := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,pow_succ]
    have hA : 0≤(4:ℝ)^k-1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
    have hX : 0≤1+3*t := by positivity
    refine (mul_le_mul_of_nonneg_right ih hX).trans ?_
    nlinarith [mul_nonneg hA (mul_nonneg ht0 (sub_nonneg.mpr ht1))]

theorem t4_rate_corridor (k : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      let c:=Real.sqrt (1-(1+2*lowerCommonD n)⁻¹)^k
      0≤c ∧ c≤1 ∧ 1-(k:ℝ)*t4FixedRateT n≤c := by
  filter_upwards [eventually_ge_atTop (12:ℕ)] with n hn
  let z := (1+2*lowerCommonD n)⁻¹
  let t := t4FixedRateT n
  let c := Real.sqrt (1-z)
  have hn1 : 1≤(n:ℝ) := by exact_mod_cast (show 1≤n by omega)
  have hn0 : 0<(n:ℝ) := by linarith
  have hc := integer_cut_polynomial_corridor (show 0≤sharedCutEta by norm_num [sharedCutEta])
    (show sharedCutEta≤1/2 by norm_num [sharedCutEta]) hn
  have hD : (n:ℝ)^(2*sharedCutEta)≤lowerCommonD n := hc.2.2.1
  have hD0 : 0<lowerCommonD n := (Real.rpow_pos_of_pos hn0 _).trans_le hD
  have hz0 : 0≤z := by unfold z; positivity
  have hz1 : z≤1 := inv_le_one_of_one_le₀ (by linarith)
  have hzt : z≤t := by
    calc
      _ ≤ ((n:ℝ)^(2*sharedCutEta))⁻¹ :=
        inv_anti₀ (Real.rpow_pos_of_pos hn0 _) (by linarith)
      _ = (n:ℝ)^(-(2*sharedCutEta)) := (Real.rpow_neg hn0.le _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [t4FixedRateA,canonicalBFLGamma,canonicalBFLM,sharedCutEta])
  have hc0 : 0≤c := Real.sqrt_nonneg _
  have hc2 : c^2=1-z := Real.sq_sqrt (by linarith)
  have hc1 : c≤1 := by nlinarith
  have hcZ : 1-z≤c := by nlinarith [mul_nonneg hc0 (sub_nonneg.mpr hc1)]
  have hBern := one_add_mul_le_pow (a:= -z) (by linarith : (-2:ℝ)≤-z) k
  change 0≤c^k ∧ c^k≤1 ∧ 1-(k:ℝ)*t≤c^k
  refine ⟨by positivity,pow_le_one₀ hc0 hc1,?_⟩
  calc
    _ ≤ 1+(k:ℝ)*(-z) := by nlinarith [mul_le_mul_of_nonneg_left hzt (Nat.cast_nonneg (α:=ℝ) k)]
    _ ≤ _ := hBern
    _ ≤ _ := pow_le_pow_left₀ (by linarith) (by linarith : 1+(-z)≤c) k

def t4FixedUpperC (k v : ℕ) : ℝ := 3*((4:ℝ)^k-1)+2+t4FixedRateK k v+5*3^k
def t4FixedLowerC (k v : ℕ) : ℝ := 4*(k:ℝ)+1+t4FixedRateK k v+5*3^k

set_option linter.unnecessarySeqFocus false in
theorem t4_fixed_envelopes_power (k v : ℕ) (hk : k≤6) :
    ∀ᶠ n : ℕ in atTop, let t := t4FixedRateT n; let a:=t4FixedRateA; let q:ℝ:=k+1
      1-t4FixedLowerC k v*t ≤ t4CutLowerNormalized a q k v n ∧
      t4CutUpperNormalized a q k v n≤1+t4FixedUpperC k v*t := by
  have hT : Tendsto t4FixedRateT atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (show 0<t4FixedRateA/4 by linarith [t4_rate_constants.1])).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))
    change Tendsto (fun n : ℕ => (n:ℝ)^(-t4FixedRateA/4)) atTop (𝓝 0)
    rw [neg_div]
    exact h
  have hB := t4_cut_beta_loss_rate (a:=t4FixedRateA) (b:=t4FixedRateA/4)
    (by linarith [t4_rate_constants.1]) (by linarith [t4_rate_constants.1])
    (by norm_num [t4FixedRateA,canonicalBFLGamma,canonicalBFLM]) k
  filter_upwards [t4_fixed_rate_budget k v hk,t4_rate_corridor k,hB,
    (t4_cut_beta_log_pointwise t4_rate_constants.1 k),
    hT.eventually (Iio_mem_nhds (show (0:ℝ)<1/3 by norm_num))]
    with n hD hC hB hP hT
  let t := t4FixedRateT n
  let a := t4FixedRateA
  let q : ℝ := (k:ℝ)+1
  let c := Real.sqrt (1-(1+2*lowerCommonD n)⁻¹)^k
  let S := t4CutS a q k n
  let P := t4CutP n ^ t4CutAlpha a k n/(t4CutP n)^k
  let R := t4CutError a q k v n/(t4CutBase n)^k
  let ρ := 5*(n:ℝ)^(-q)/(t4CutP n)^k
  rcases hD with ⟨ht0,ht1,hS,⟨hR0,hR⟩,⟨hρ0,hρ⟩,hNom⟩
  rcases hC with ⟨hc0,hc1,hc⟩
  change 0≤t at ht0
  change t≤1 at ht1
  change S≤1+2*t at hS
  change 0≤R at hR0
  change R≤t4FixedRateK k v*t at hR
  change 0≤ρ at hρ0
  change ρ≤5*3^k*t at hρ
  change 0≤c at hc0
  change c≤1 at hc1
  change 1-(k:ℝ)*t≤c at hc
  have hS0 : 0≤S := Real.exp_nonneg _
  have htSmall : t<1/3 := hT
  have ht0' : 0≤1-3*t := by linarith
  have hPow1 : (1-3*t)^k≤1 := pow_le_one₀ ht0' (by linarith)
  have hPow' := one_add_mul_le_pow (a:= -(3*t)) (by linarith : (-2:ℝ)≤-(3*t)) k
  have hPow : 1-3*(k:ℝ)*t≤(1-3*t)^k := by
    convert hPow' using 1 <;> ring
  have hB' : 1-t≤P := by
    rw [←neg_div] at hB
    change 1-P≤t at hB
    linarith
  have hP1 : P≤1 := sub_nonneg.mp hP.1
  have hY1 : P-ρ≤1 := by linarith
  have hProdL : (1-3*t)^k+(P-ρ)-1 ≤ (1-3*t)^k*(P-ρ) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hPow1) (sub_nonneg.mpr hY1)]
  have hPtot : (1-3*t)^k*(P-ρ)-R≤1 := by
    have h := mul_le_mul_of_nonneg_left hY1 (pow_nonneg ht0' k)
    nlinarith
  constructor
  · change 1-t4FixedLowerC k v*t≤((1-3*t)^k*(P-ρ)-R)*c
    have hL := mul_nonneg (sub_nonneg.mpr hPtot) (sub_nonneg.mpr hc1)
    unfold t4FixedLowerC
    nlinarith only [hL,hPow,hProdL,hB',hR,hρ,hc]
  · change (1+3*t)^k*S+R+5*(n:ℝ)^(-q)/(t4CutBase n)^k≤1+t4FixedUpperC k v*t
    have hUp := t4_rate_pow_upper k ht0 ht1
    have hA : 0≤((4:ℝ)^k-1) := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
    have h := mul_le_mul hUp hS hS0 (by positivity : 0≤1+((4:ℝ)^k-1)*t)
    have hX := mul_nonneg hA (mul_nonneg ht0 (sub_nonneg.mpr ht1))
    unfold t4FixedUpperC
    nlinarith only [h,hX,hR,hNom]
theorem t4_template_two_sided_power (k v : ℕ) (hk : 2≤k) (hk6 : k≤6) :
    ∀ᶠ n : ℕ in atTop, ∀ (F : Finset Edge),F.card=k →
      (∀ e∈F,e∈physicalCompleteGraph n) →
      (∀ t : Offer,¬faceEdges t⊆F) →
      ∀ labels : Fin v→ℕ,
      (∀ e∈F,e.1∈univ.image labels ∧ e.2∈univ.image labels) →
        1-t4FixedLowerC k v*t4FixedRateT n≤t4OriginalPositive n F/(t4Nominal n)^k ∧
        t4OriginalPositive n F/(t4Nominal n)^k≤1+t4FixedUpperC k v*t4FixedRateT n := by
  have hq : 0≤(k:ℝ)+1 := by positivity
  have hUp := t4_fixed_template_upper_normalized t4_rate_constants.1 t4_rate_constants.2.1 hq k v hk
  have hLo := t4_fixed_template_lower_normalized t4_rate_constants.1 t4_rate_constants.2.1 hq k v hk
  filter_upwards [hUp,hLo,t4_fixed_envelopes_power k v hk6] with n hU hL hB
  intro F hF hC hT labels hLabels
  exact ⟨hB.1.trans (hL F hF hC hT labels hLabels),(hU F hF hC hT labels hLabels).trans hB.2⟩
end
end JSP960.BookPrivateCavity.SameM
