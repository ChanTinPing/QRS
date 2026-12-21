module

public import BookPrivateCavitySameMStaticPositiveT4Finish
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM
open Finset Filter
open JSP960.BookPrivateCavity JSP960.BookJointSurvival.Timeline JSP960.BookJointSurvival JSP960.BookSingleSurvival
open JSP960.CodegreeMomentAssembly JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.RemovalTerminalLaw
open IntegerCut OffPathEnvelope SpreadFromGuard
open scoped Classical Topology
noncomputable section

def t4CutUpperNormalized (a q : ℝ) (k v n : ℕ) : ℝ :=
  (1+3*(n:ℝ)^(-a/4))^k*t4CutS a q k n+
    t4CutError a q k v n/(t4CutBase n)^k+5*(n:ℝ)^(-q)/(t4CutBase n)^k

set_option maxHeartbeats 950000 in
theorem t4_fixed_template_upper_normalized {a q : ℝ} (ha : 0<a) (haΓ : a<canonicalBFLGamma)
    (hq : 0≤q) (k v : ℕ) (hk : 2≤k) :
    ∀ᶠ n : ℕ in atTop, ∀ (F : Finset Edge),F.card=k →
      (∀ e∈F,e∈physicalCompleteGraph n) →
      (∀ t : Offer,¬faceEdges t⊆F) →
      ∀ labels : Fin v→ℕ,
      (∀ e∈F,e.1∈Finset.univ.image labels ∧ e.2∈Finset.univ.image labels) →
        t4OriginalPositive n F/(t4Nominal n)^k≤t4CutUpperNormalized a q k v n := by
  classical
  have hLoss := (t4_cut_spread_limit ha q hq k).1
  have hSmall := (t4_cut_beta_log_limit ha k).1
  filter_upwards [t4_original_positive_quantitative ha haΓ q hq,hLoss,hSmall,
    eventually_ge_atTop (12:ℕ)] with n hTrue hLoss hSmall hn
  intro F hF hStart hFree labels hKnown
  let U := Finset.univ.image labels
  let p := t4CutP n
  let Q := benchmark (lowerCommonD n) 1
  let S := t4CutS a q k n
  let R := t4CutError a q k v n
  let b := t4CutBase n
  let Nom := t4Nominal n
  let P := t4OriginalPositive n F
  let ε := 3*(n:ℝ)^(-a/4)
  let ρ := 5*(n:ℝ)^(-q)
  have hn0 : 0<n := by omega
  have hx : 0<(n:ℝ) := by exact_mod_cast hn0
  have hco := integer_cut_polynomial_corridor (show 0≤sharedCutEta by norm_num [sharedCutEta])
    (show sharedCutEta≤1/2 by norm_num [sharedCutEta]) hn
  have hp : 0<p := (Real.rpow_pos_of_pos hx _).trans_le hco.1
  have hD : 0<lowerCommonD n := (Real.rpow_pos_of_pos hx _).trans_le hco.2.2.1
  have hQ : 0<Q := benchmark_pos hD.le (by norm_num)
  have hb : 0<b := mul_pos hp hQ
  have hnom : 0<Nom := inv_pos.mpr (Real.sqrt_pos.2 (by positivity))
  have hU0 : U.card≤v := (Finset.card_image_le).trans (by simp)
  have hUc : (U.card:ℝ)≤v := by exact_mod_cast hU0
  have hbd : t4CutB a k n<1 := hSmall.trans_lt (by norm_num)
  have hGL : spreadLoss (F.card+6*t4Depth q n+1) ((n:ℝ)^(2*sharedCutEta)) ((n:ℝ)^(-a))≤1 := by
    rw [hF]
    exact hLoss
  have hTrue' := hTrue F (hF.symm ▸ hk) hStart hFree v labels hKnown hGL
    (show 3*((F.card:ℝ)*((1+(n:ℝ)^(-a))/(1-(n:ℝ)^(-a))))/t4CutM n<1 by rw [hF]; exact hbd)
  try dsimp only at hTrue'
  rw [hF] at hTrue'
  let Q0 := (k:ℝ)^2*((n:ℝ)^(-q)*S*p^k+S*p^(k+1)*
    ((U.card:ℝ)^2+16*((v:ℝ)+4)/((3:ℝ)/4)^2*(scale (lowerCommonD n))^27))
  have hRisk : Q0≤R := by
    have hv2 := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) U.card) hUc 2
    have hS0 : 0≤S := Real.exp_nonneg _
    change _≤ (k:ℝ)^2*((n:ℝ)^(-q)*S*p^k+S*p^(k+1)*
      ((v:ℝ)^2+16*((v:ℝ)+4)/((3:ℝ)/4)^2*(scale (lowerCommonD n))^27))
    dsimp only [Q0]
    gcongr
  have hPraw : P≤(1+ε)^k*Q^k*(S*p^k)+Q0+ρ := hTrue'.2
  have hPhi : P≤(1+ε)^k*Q^k*(S*p^k)+R+ρ := by linarith only [hPraw,hRisk]
  have hBN : P/b^k≤t4CutUpperNormalized a q k v n := by
    apply (div_le_iff₀ (pow_pos hb _)).mpr
    convert hPhi using 1
    change ((1+ε)^k*S+R/(p*Q)^k+ρ/(p*Q)^k)*(p*Q)^k =
      (1+ε)^k*Q^k*(S*p^k)+R+ρ
    rw [mul_pow]
    field_simp [hp.ne',hQ.ne']
    ring
  have hcEq := t4_benchmark_cut_correction hn0 hp (rfl : lowerCommonD n=(n:ℝ)*p^2)
  have hbase : b≤Nom := by
    change p*Q≤Nom
    rw [hcEq]
    have hRoot : Real.sqrt (1-(1+2*lowerCommonD n)⁻¹)≤1 := by
      rw [←Real.sqrt_one]
      apply Real.sqrt_le_sqrt
      linarith only [show 0≤(1+2*lowerCommonD n)⁻¹ by positivity]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hRoot hnom.le
  have hP0 : 0≤P := by
    unfold P t4OriginalPositive prob
    exact sum_nonneg (fun r hr=>mul_nonneg ((actualRankLaw (physicalCompleteOffers n)).weight_nonneg r hr)
      (by unfold bit; split <;> norm_num))
  exact (div_le_div_of_nonneg_left hP0 (pow_pos hb _) (pow_le_pow_left₀ hb.le hbase _)).trans hBN

end
end JSP960.BookPrivateCavity.SameM

