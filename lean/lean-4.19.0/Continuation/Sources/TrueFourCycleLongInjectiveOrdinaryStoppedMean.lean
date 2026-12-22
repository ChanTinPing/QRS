module

public import TrueFourCycleLongInjectiveActualWidePointwise
public import TrueFourCycleLongInjectiveAcceptedHarmonic
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Filter Finset Set MeasureTheory JSP960.TrueFourCycle JSP960.BookPrivateCavity
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators Topology Interval
noncomputable section

/-- Pointwise guarded transport. The terminal visit is tested at its
actual accepted index, and averaging never requires extending the
charge to a graph outside the good corridor. -/
theorem longInjective_guarded_mean_cap
    (T : Finset Offer) (good : ℕ→Graph→Prop) (F : Graph→ℝ) (C : ℝ) (hC : 0≤C)
    (r i : ℕ) (G : Graph) (hF : ∀ H,good (i+r) H→F H≤C) :
    guardedHostMean T good F r i G≤C := by
  induction r generalizing i G with
  | zero =>
    by_cases hg : good i G
    · simpa only [guardedHostMean,hg,ite_true] using hF G (by simpa only [Nat.add_zero] using hg)
    · simpa only [guardedHostMean,hg,ite_false] using hC
  | succ r ih =>
    by_cases hg : good i G
    · rw [guardedHostMean,ite_eq_left hg]
      let A := liveProposals T G
      by_cases hA : A.Nonempty
      · have hc : 0<(A.card:ℝ) := by exact_mod_cast hA.card_pos
        change (∑ τ∈A,guardedHostMean T good F r (i+1) (removeOffer G τ))/(A.card:ℝ)≤C
        apply (div_le_iff₀ hc).mpr
        calc
          _ ≤ ∑ _τ∈A,C := sum_le_sum (fun τ _=>ih (i+1) (removeOffer G τ) (by
            intro H hH
            apply hF H
            simpa only [show i+1+r=i+(r+1) by omega] using hH))
          _ = _ := by simp [nsmul_eq_mul,mul_comm]
      · have h0 : A=∅ := not_nonempty_iff_eq_empty.mp hA
        change (∑ τ∈A,guardedHostMean T good F r (i+1) (removeOffer G τ))/(A.card:ℝ)≤C
        simp [h0,hC]
    · simpa only [guardedHostMean,hg,ite_false] using hC

def longInjectiveOrdinaryLongBill (C : ℝ) (N i : ℕ) : ℝ :=
  (12*C)*(N:ℝ)^(-longInjectiveGradGain/2)/Real.sqrt (sharedBFLD N i)+
    (972*Real.exp 1)*(N:ℝ)^(-5:ℝ)+(N:ℝ)^(-3:ℝ)

theorem longInjective_ordinary_bill_nonnegative (C : ℝ) (hC : 0≤C) (N i : ℕ) :
    0≤longInjectiveOrdinaryLongBill C N i := by
  unfold longInjectiveOrdinaryLongBill
  positivity

theorem longInjective_ordinary_long_weighted_host_mean
    (N i : ℕ) (T : Finset Offer) (good : ℕ→Graph→Prop) (G : Graph)
    (F : Graph→ℝ→ℝ) (_hF : ∀ H,Continuous (F H))
    (C : ℝ) (hC : 0≤C)
    (hBill : ∀ H,good i H→∀ b∈Icc (0:ℝ) 1,|F H b|≤longInjectiveOrdinaryLongBill C N i) :
    guardedHostMean T good (fun H=>|∫ b in (0:ℝ)..1,(1-b)*F H b|) i 0 G≤
      longInjectiveOrdinaryLongBill C N i := by
  apply longInjective_guarded_mean_cap T good _ _ (longInjective_ordinary_bill_nonnegative C hC N i)
  intro H hH
  rw [zero_add] at hH
  have hPoint (b : ℝ) (hb : b∈uIoc (0:ℝ) 1) :
      ‖(1-b)*F H b‖≤longInjectiveOrdinaryLongBill C N i := by
    have hb : b∈Set.Icc (0:ℝ) 1 := by
      rw [←Set.uIcc_of_le zero_le_one]
      exact Set.uIoc_subset_uIcc hb
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sub_nonneg.mpr hb.2)]
    exact (mul_le_mul_of_nonneg_left (hBill H hH b hb) (sub_nonneg.mpr hb.2)).trans
      (mul_le_of_le_one_left (longInjective_ordinary_bill_nonnegative C hC N i) (by linarith only [hb.1]))
  simpa only [Real.norm_eq_abs,sub_zero,abs_one,mul_one,one_mul] using
    (intervalIntegral.norm_integral_le_of_norm_le_const (f:=fun b=>(1-b)*F H b) hPoint)

/-- Summed stopped bill on *any* deterministic subset of the same H.
In particular taking a late .25 window cannot increase the cost. -/
theorem longInjective_ordinary_long_harmonic_window
    (C : ℝ) (hC : 0≤C) (A : ℕ→Finset ℕ) (hA : ∀ N,A N⊆range (lowerCommonSteps N)) :
    Tendsto (fun N:ℕ=>(∑ i∈A N,longInjectiveOrdinaryLongBill C N i)/(N:ℝ)^(3/2:ℝ))
      atTop (𝓝 0) := by
  have hg : 0<longInjectiveGradGain := longInjective_exponents.1.trans longInjective_exponents.2.1
  have hH := ((isLittleO_log_rpow_atTop (show 0<longInjectiveGradGain/2 by linarith)).tendsto_div_nhds_zero).comp
    tendsto_natCast_atTop_atTop
  have hP := ((tendsto_rpow_neg_atTop (by norm_num : 0<(5/2:ℝ))).comp
    tendsto_natCast_atTop_atTop).const_mul (972*Real.exp 1+1)
  have hLim := (hH.const_mul (12*C)).add hP
  simp only [mul_zero,add_zero] at hLim
  apply squeeze_zero' _ _ hLim
  · exact Filter.Eventually.of_forall (fun N=>div_nonneg
      (sum_nonneg fun i _=>longInjective_ordinary_bill_nonnegative C hC N i)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  · filter_upwards [eventually_ge_atTop (12:ℕ)] with N hn
    let x := (N:ℝ)
    let K := (972*Real.exp 1)
    have hx : 0<x := by unfold x; exact_mod_cast (show 0<N by omega)
    have h1 : 1≤x := by unfold x; exact_mod_cast (show 1≤N by omega)
    have h' := sum_le_sum_of_subset_of_nonneg (hA N)
      (fun i _ _=>longInjective_ordinary_bill_nonnegative C hC N i)
    apply (div_le_div_of_nonneg_right h' (Real.rpow_nonneg hx.le _)).trans
    unfold longInjectiveOrdinaryLongBill
    rw [div_eq_mul_inv]
    simp only [sum_add_distrib,sum_const,nsmul_eq_mul,card_range]
    let hsum := ∑ i∈range (lowerCommonSteps N),1/Real.sqrt (sharedBFLD N i)
    have hE (i : ℕ) : 12*C*x^(-longInjectiveGradGain/2)/Real.sqrt (sharedBFLD N i) =
        (12*C*x^(-longInjectiveGradGain/2))*(1/Real.sqrt (sharedBFLD N i)) := by rw [←mul_div_assoc,mul_one]
    have hS := longInjective_accepted_harmonic N hn
    have hT : (lowerCommonSteps N:ℝ)≤x^2 := by
      unfold x
      exact_mod_cast longInjective_actual_shared_steps_le_square N hn
    have hp : x^(-5:ℝ)≤x^(-3:ℝ) :=
      Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
    have hCst : 0≤K := by unfold K; positivity
    have hTail : (lowerCommonSteps N:ℝ)*K*x^(-5:ℝ)
        +(lowerCommonSteps N:ℝ)*x^(-3:ℝ)≤(K+1)*x^(-1:ℝ) := by
      calc
        _ ≤ x^2*K*x^(-3:ℝ)+x^2*x^(-3:ℝ) := by gcongr
        _ = (K+1)*x^(-1:ℝ) := by
          rw [show x^2*K*x^(-3:ℝ)+x^2*x^(-3:ℝ)=(K+1)*(x^2*x^(-3:ℝ)) by ring]
          rw [←Real.rpow_natCast,←Real.rpow_add hx]; norm_num
    have hMain : (12*C*x^(-longInjectiveGradGain/2))*hsum≤
        (12*C*x^(-longInjectiveGradGain/2))*(x^(3/2:ℝ)*Real.log x) :=
      mul_le_mul_of_nonneg_left hS (by positivity)
    change ((∑ i∈range (lowerCommonSteps N),
      12*C*x^(-longInjectiveGradGain/2)/Real.sqrt (sharedBFLD N i))+
        (lowerCommonSteps N:ℝ)*(K*x^(-5:ℝ))+(lowerCommonSteps N:ℝ)*x^(-3:ℝ))*
        (x^(3/2:ℝ))⁻¹ ≤ _
    simp_rw [hE]
    rw [←mul_sum]
    change ((12*C*x^(-longInjectiveGradGain/2))*hsum+
       (lowerCommonSteps N:ℝ)*(K*x^(-5:ℝ))+(lowerCommonSteps N:ℝ)*x^(-3:ℝ))*
        (x^(3/2:ℝ))⁻¹≤_
    have H : (12*C*x^(-longInjectiveGradGain/2))*hsum+
       (lowerCommonSteps N:ℝ)*(K*x^(-5:ℝ))+(lowerCommonSteps N:ℝ)*x^(-3:ℝ)≤
       (12*C*x^(-longInjectiveGradGain/2))*(x^(3/2:ℝ)*Real.log x)+(K+1)*x^(-1:ℝ) := by
      nlinarith only [hMain,hTail]
    refine (mul_le_mul_of_nonneg_right H (by positivity)).trans_eq ?_
    change _ = (12*C)*(Real.log x/x^(longInjectiveGradGain/2))+(K+1)*x^(-(5/2:ℝ))
    have hR : x^(-longInjectiveGradGain/2)=(x^(longInjectiveGradGain/2))⁻¹ := by
      rw [show -longInjectiveGradGain/2= -(longInjectiveGradGain/2) by ring,Real.rpow_neg hx.le]
    have hS' : x^(-1:ℝ)*(x^(3/2:ℝ))⁻¹=x^(-(5/2:ℝ)) := by
      rw [←Real.rpow_neg hx.le,←Real.rpow_add hx]; norm_num
    rw [hR,show ((12*C*(x^(longInjectiveGradGain/2))⁻¹)*(x^(3/2:ℝ)*Real.log x)+
        (K+1)*x^(-1:ℝ))*(x^(3/2:ℝ))⁻¹ =
      (12*C*(x^(longInjectiveGradGain/2))⁻¹*Real.log x)*
        (x^(3/2:ℝ)*(x^(3/2:ℝ))⁻¹)+(K+1)*(x^(-1:ℝ)*(x^(3/2:ℝ))⁻¹) by ring,
      mul_inv_cancel₀ (Real.rpow_pos_of_pos hx _).ne',mul_one,hS']
    ring
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
