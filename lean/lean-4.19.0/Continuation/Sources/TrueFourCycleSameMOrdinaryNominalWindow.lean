module

public import TrueFourCycleSameMOrdinaryQuarterInitializer
@[expose] public section

/-! Source-only: actual signed nominal private lower tail after a
random guarded quarter start. The sole new stochastic input here is
the nonnegative cumulative negative debit on that same rank law. -/
namespace JSP960.TrueFourCycle
open Finset Real Filter JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.IntegerCut
open JSP960.BookSingleSurvival.PrefixMixture JSP960.CodegreeMomentAssembly JSP960.TerminalDegreeAdaptive
open scoped Classical BigOperators Topology
noncomputable section

def ordinaryPostQuarterDebitSmall (r : ℕ) (a : ℝ) (base : Offer) : Prop :=
  Tendsto (fun n : ℕ =>
    ordinaryNativeWindowDebit n r (actualCut (1/4:ℝ) n) a base (ordinaryNominalCenter n) /
      (n:ℝ)^(3/2:ℝ)) atTop (𝓝 0)

theorem ordinary_nominal_center_window_caps {n : ℕ} (hn : 1≤n) :
    0≤ordinaryNominalCenter n ∧ ordinaryNominalCenter n*√(n:ℝ)≤4 := by
  have hN : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  constructor
  · unfold ordinaryNominalCenter nativeDegreeScale
    positivity
  · unfold ordinaryNominalCenter nativeDegreeScale
    calc
      √((n:ℝ)/2)/(n:ℝ)*√(n:ℝ) ≤ √(n:ℝ)/(n:ℝ)*√(n:ℝ) :=
        mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (by linarith only [hN])) hN.le)
          (Real.sqrt_nonneg _)
      _ = 1 := by
        calc
          _ = (√(n:ℝ))^2/(n:ℝ) := by ring
          _ = 1 := by rw [Real.sq_sqrt hN.le,div_self hN.ne']
      _ ≤ 4 := by norm_num

private theorem ordinary_const_rpow_window_tail (K : ℝ) {e w : ℝ} (h : e<w) :
    Tendsto (fun n : ℕ=>K*((n:ℝ)^e)/(n:ℝ)^w) atTop (𝓝 0) := by
  have hcast := (tendsto_natCast_atTop_atTop :
    Tendsto (fun n : ℕ=>(n:ℝ)) atTop atTop)
  have H := ((tendsto_rpow_neg_atTop (sub_pos.mpr h)).comp hcast).const_mul K
  simp only [mul_zero] at H
  apply H.congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  have hn' : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  change K*(n:ℝ)^(-(w-e))=K*(n:ℝ)^e/(n:ℝ)^w
  rw [show -(w-e)=e-w by ring,Real.rpow_sub hn']
  ring

set_option maxHeartbeats 900000 in
theorem ordinary_actual_nominal_private_guarded_tail {a v : ℝ} (ha : 0<a)
    (ha' : a/4≤2*sharedCutEta) (hv : 0<v) (hv' : v≤canonicalBFLGamma/10000)
    (r : ℕ) (base : Offer) (hDebit : ordinaryPostQuarterDebitSmall r a base)
    (ε : ℝ) (hε : 0<ε) :
    Tendsto (fun n : ℕ=>prob (actualRankLaw (physicalCompleteOffers n))
      (ordinaryNativePrefixPrivateBad n r (lowerCommonSteps n) a base
        (ordinaryNominalCenter n) (ε*(n:ℝ)^(3/2:ℝ)))) atTop (𝓝 0) := by
  classical
  let c : ℝ := ε/4
  let D (n : ℕ) :=
    ordinaryNativeWindowDebit n r (actualCut (1/4:ℝ) n) a base (ordinaryNominalCenter n)
  let B₁ (n : ℕ) := 3*(n:ℝ)^(-1:ℝ)/(n:ℝ)^(0:ℝ)
  let B₂ (n : ℕ) := ((4*262144^2:ℝ)/c^2)*(n:ℝ)^(9/4:ℝ)/(n:ℝ)^(3:ℝ)
  let B₃ (n : ℕ) := (4294967296/c)*(n:ℝ)^(7/5:ℝ)/(n:ℝ)^(3/2:ℝ)
  let B₄ (n : ℕ) := (4194304/c^2)*(n:ℝ)^(5/2-sharedCutEta+128*v)/(n:ℝ)^(3:ℝ)
  let B₅ (n : ℕ) := (1/c)*(D n/(n:ℝ)^(3/2:ℝ))
  let B₆ (n : ℕ) := (384/c)*(n:ℝ)^(3/2-sharedCutEta+64*v)/(n:ℝ)^(3/2:ℝ)
  have hTop : 64*(canonicalBFLGamma/10000)<sharedCutEta := by
    norm_num [canonicalBFLGamma,canonicalBFLM,sharedCutEta]
  have hEta : 64*v<sharedCutEta :=
    (mul_le_mul_of_nonneg_left hv' (by norm_num : (0:ℝ)≤64)).trans_lt hTop
  have h₁ : Tendsto B₁ atTop (𝓝 0) := ordinary_const_rpow_window_tail 3 (by norm_num)
  have h₂ : Tendsto B₂ atTop (𝓝 0) := ordinary_const_rpow_window_tail _ (by norm_num)
  have h₃ : Tendsto B₃ atTop (𝓝 0) := ordinary_const_rpow_window_tail _ (by norm_num)
  have h₄ : Tendsto B₄ atTop (𝓝 0) :=
    ordinary_const_rpow_window_tail _ (by linarith only [hEta,show sharedCutEta<1/2 by norm_num [sharedCutEta]])
  have h₅ : Tendsto B₅ atTop (𝓝 0) := by
    have H : Tendsto (fun n=>D n/(n:ℝ)^(3/2:ℝ)) atTop (𝓝 0) := hDebit
    simpa only [mul_zero] using H.const_mul (1/c)
  have h₆ : Tendsto B₆ atTop (𝓝 0) := ordinary_const_rpow_window_tail _ (by linarith only [hEta])
  have hLim := ((h₁.add h₂).add h₃).add ((h₄.add h₅).add h₆)
  simp only [add_zero] at hLim
  refine squeeze_zero' (Eventually.of_forall (fun n=>?_)) ?_ hLim
  · unfold prob
    exact sum_nonneg fun ξ hξ=>mul_nonneg ((actualRankLaw _).weight_nonneg ξ hξ)
      (by unfold bit; split <;> norm_num)
  · filter_upwards [eventually_ordinary_quarter_private_initial_tail ha ha' hv hv'
        (ε/2) (by positivity),
      eventually_ordinary_actual_window_negative_debit ha ha' hv hv',
      eventually_ge_atTop (1:ℕ)] with n hInit hWindow hn
    let N := (n:ℝ)
    let A := actualCut (1/4:ℝ) n
    let u : ℝ := c*N^(3/2:ℝ)
    have hN : 0<N := by unfold N; exact_mod_cast (show 0<n by omega)
    have hp : 0<N^(3/2:ℝ) := Real.rpow_pos_of_pos hN _
    have hc : 0<c := by unfold c; positivity
    have hu : 0<u := mul_pos hc hp
    obtain ⟨hq,hqCap⟩ := ordinary_nominal_center_window_caps hn
    have hStep := hWindow r A (ordinary_quarter_cut_le_shared n hn) base
      (ordinaryNominalCenter n) hq hqCap ((ε/2)*N^(3/2:ℝ)) u hu
    have hLen : (ε/2)*N^(3/2:ℝ)+2*u = ε*N^(3/2:ℝ) := by unfold u c; ring
    rw [hLen] at hStep
    have hInitial := hInit r base
    dsimp only at hInitial
    have hSq : u^2=c^2*N^(3:ℝ) := by
      unfold u
      rw [mul_pow,←Real.rpow_mul_natCast hN.le]
      norm_num
    have hHalf : (ε/2/4)*N^(3/2:ℝ)=u/2 := by unfold u c; ring
    have hInitBound := hStep.trans (add_le_add_right hInitial _)
    change _ ≤ ((B₁ n+B₂ n)+B₃ n)+((B₄ n+B₅ n)+B₆ n)
    apply hInitBound.trans
    change
      (3*N^(-1:ℝ)+(262144^2:ℝ)*N^(9/4:ℝ)/((ε/2/4)*N^(3/2:ℝ))^2+
        2147483648*N^(7/5:ℝ)/((ε/2/4)*N^(3/2:ℝ)))+
        (4194304*N^(5/2-sharedCutEta+128*v)/u^2+
          (D n+384*N^(3/2-sharedCutEta+64*v))/u) ≤ _
    rw [hHalf,div_pow,hSq]
    unfold B₁ B₂ B₃ B₄ B₅ B₆
    simp only [Real.rpow_zero,div_one]
    apply le_of_eq
    have hp3 : 0<N^(3:ℝ) := Real.rpow_pos_of_pos hN _
    change _=((3*N^(-1:ℝ)+((4*262144^2:ℝ)/c^2)*N^(9/4:ℝ)/N^(3:ℝ))+
      (4294967296/c)*N^(7/5:ℝ)/N^(3/2:ℝ))+
      (((4194304/c^2)*N^(5/2-sharedCutEta+128*v)/N^(3:ℝ)+
        (1/c)*(D n/N^(3/2:ℝ)))+(384/c)*N^(3/2-sharedCutEta+64*v)/N^(3/2:ℝ))
    unfold u
    field_simp [hc.ne',hp.ne',hp3.ne']
    ring

#print axioms ordinary_nominal_center_window_caps
#print axioms ordinary_actual_nominal_private_guarded_tail
end
end JSP960.TrueFourCycle
