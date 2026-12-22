module

public import CriticalQueryTrueResidualForestT4UpperNormalized
public import CriticalQueryTrueResidualForestT4SpreadPower
public import CriticalQueryTrueResidualForestT4ErrorRate
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM
open Finset Filter
open JSP960.BookPrivateCavity JSP960.BookJointSurvival.Timeline JSP960.BookJointSurvival JSP960.BookSingleSurvival
open JSP960.RemovalProcess JSP960.TerminalInvariants
open IntegerCut OffPathEnvelope
open scoped Classical Topology
noncomputable section

def forestT4RateExponent : ℝ := canonicalBFLGamma/8
def forestT4RateConstant : ℝ :=
  3*4095+2+3*(36*(3^6+2*t4CutErrorConstant 6*3^6))+5*3^6

theorem forestT4RateExponent_pos : 0<forestT4RateExponent := by
  norm_num [forestT4RateExponent,canonicalBFLGamma,canonicalBFLM]

theorem forestT4RateConstant_nonneg : 0≤forestT4RateConstant := by
  unfold forestT4RateConstant t4CutErrorConstant
  positivity

private theorem t4_pow6_affine_bound (t : ℝ) (ht0 : 0≤t) (ht1 : t≤1) :
    (1+3*t)^6≤1+4095*t := by
  nlinarith only [pow_le_of_le_one ht0 ht1 (show (2:ℕ)≠0 by decide),
    pow_le_of_le_one ht0 ht1 (show (3:ℕ)≠0 by decide),
    pow_le_of_le_one ht0 ht1 (show (4:ℕ)≠0 by decide),
    pow_le_of_le_one ht0 ht1 (show (5:ℕ)≠0 by decide),
    pow_le_of_le_one ht0 ht1 (show (6:ℕ)≠0 by decide)]

set_option maxHeartbeats 600000 in
theorem t4_six_upper_power :
    ∀ᶠ n : ℕ in atTop, ∀ (F : Finset Edge),F.card=6 →
      (∀ e∈F,e∈physicalCompleteGraph n) →
      (∀ t : Offer,¬faceEdges t⊆F) →
      ∀ labels : Fin 6→ℕ,
      (∀ e∈F,e.1∈Finset.univ.image labels ∧ e.2∈Finset.univ.image labels) →
        t4OriginalPositive n F/(t4Nominal n)^6≤
          1+forestT4RateConstant*(n:ℝ)^(-forestT4RateExponent) := by
  let a := canonicalBFLGamma/2
  have ha : 0<a := by norm_num [a,canonicalBFLGamma,canonicalBFLM]
  have haΓ : a<canonicalBFLGamma := by norm_num [a,canonicalBFLGamma,canonicalBFLM]
  have haη : a≤2*sharedCutEta := by norm_num [a,canonicalBFLGamma,canonicalBFLM,sharedCutEta]
  have ho := t4_fixed_template_upper_normalized ha haΓ (q:=7) (by norm_num) 6 6 (by decide)
  have hSp := t4_cut_spread_power_upper ha haη 7 (by norm_num) 6
  have hErr := t4_cut_errors_pointwise_rate a 7 6 6
  filter_upwards [ho,hSp,hErr,eventually_ge_atTop (1:ℕ)] with n hOrg hSp hErr hn
  have hn1 : 1≤(n:ℝ) := by exact_mod_cast hn
  let t := (n:ℝ)^(-a/4)
  let S := t4CutS a 7 6 n
  let K := 36*(3^6+2*t4CutErrorConstant 6*3^6)
  have hK : 0≤K := by unfold K t4CutErrorConstant; positivity
  have ht0 : 0≤t := by unfold t; positivity
  have ht1 : t≤1 := by unfold t; exact Real.rpow_le_one_of_one_le_of_nonpos hn1 (by linarith)
  have hs : S≤1+2*t := hSp.trans (add_le_add_right (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hn1 (show -a/2≤ -a/4 by linarith)) (by norm_num)) 1)
  have hs3 : S≤3 := by linarith only [hs,ht1]
  have htR : (n:ℝ)^(-7+sharedCutEta*(6:ℝ))≤t :=
    Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [a,canonicalBFLGamma,canonicalBFLM,sharedCutEta])
  have htR' : (n:ℝ)^(((6:ℝ)+55)*sharedCutEta-1/2)≤t :=
    Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [a,canonicalBFLGamma,canonicalBFLM,sharedCutEta])
  have htRho : (n:ℝ)^(-7+(6:ℝ))≤t :=
    Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [a,canonicalBFLGamma,canonicalBFLM])
  have hS0 : 0≤S := Real.exp_nonneg _
  have hER : t4CutError a 7 6 6 n/(t4CutBase n)^6≤3*K*t := by
    have hC : 0≤2*t4CutErrorConstant 6*3^6 := by unfold t4CutErrorConstant; positivity
    refine hErr.2.1.trans ?_
    have he := add_le_add (mul_le_mul_of_nonneg_left htR (show (0:ℝ)≤3^6 by norm_num))
      (mul_le_mul_of_nonneg_left htR' hC)
    have hh := mul_le_mul_of_nonneg_right he hS0
    have hh' := (mul_le_mul_of_nonneg_left hh (show (0:ℝ)≤(6:ℝ)^2 by positivity)).trans_eq
      (by unfold K; ring : (6:ℝ)^2*((3^6*t+2*t4CutErrorConstant 6*3^6*t)*S)=K*t*S)
    exact hh'.trans ((mul_le_mul_of_nonneg_left hs3 (mul_nonneg hK ht0)).trans_eq (by ring))
  have hP : 5*(n:ℝ)^(-7:ℝ)/(t4CutBase n)^6≤5*3^6*t :=
    hErr.2.2.2.1.trans (mul_le_mul_of_nonneg_left htRho (by norm_num))
  have hB : (1+3*t)^6*S≤1+(3*4095+2)*t := by
    have hM := mul_le_mul (t4_pow6_affine_bound t ht0 ht1) hs hS0 (by positivity : 0≤1+4095*t)
    exact hM.trans (by nlinarith only [mul_nonneg ht0 (sub_nonneg.mpr ht1)])
  have hNorm : t4CutUpperNormalized a 7 6 6 n≤1+forestT4RateConstant*t := by
    unfold t4CutUpperNormalized forestT4RateConstant
    exact (add_le_add (add_le_add hB hER) hP).trans_eq (by unfold K; ring)
  intro F hF hS hFree labels hKnown
  exact (hOrg F hF hS hFree labels hKnown).trans (hNorm.trans_eq (by
    unfold t a forestT4RateExponent
    congr 3
    ring))

end
end JSP960.BookPrivateCavity.SameM

