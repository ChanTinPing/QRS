module

public import BookJointSurvivalSharedWheelCut
@[expose] public section

/-! The pure margins in PaddedLoggedUpperTracker at the common cut.
In particular neither log-time spreading nor logical history capacity
imposes any hidden conflict on the real row count. -/

namespace JSP960.BookJointSurvival.Timeline
open JSP960.BookSingleSurvival.IntegerCut Filter
open scoped Topology

structure SharedPureTrackerMargins (c u : ℝ) (δ : ℕ → ℝ) (n : ℕ) : Prop where
  hD : 0 < sharedUpperDepth n
  hB : 0 < sharedUpperRows n
  hdlo : (n:ℝ)^u ≤ lowerCommonD n
  hdhi : lowerCommonD n ≤ n
  hδ₀ : 0 ≤ δ n
  hδ : δ n ≤ (n:ℝ)^(-u)
  hδ₁ : δ n ≤ 1
  hPaid : ((sharedUpperRoots c n)^2+allowedRetainedBudget (sharedUpperRoots c n) 4:ℕ) ≤ (n:ℝ)^(u/4)
  hCut : 8*Real.exp 1*lowerCommonD n ≤ (sharedUpperDepth n:ℝ)
  hMass : 0 < lowerCommonM₀ n-3*(lowerCommonSteps n:ℝ)
  hEll : 0 ≤ lowerCommonEll n
  hSmall : inducedSpreadLoss (bookSupportCap (sharedUpperRoots c n) 4 (sharedUpperDepth n))
    n (lowerCommonP n) (δ n) (lowerCommonEll n) ≤ 1

set_option maxHeartbeats 950000 in
theorem shared_cut_pure_tracker_margins {c u : ℝ} (hc : 0 < c) (hu : 0 < u)
    (huThin : u ≤ sharedCutEta) (δ : ℕ → ℝ)
    (hδ : ∀ᶠ n : ℕ in atTop, 0 ≤ δ n ∧ δ n ≤ (n:ℝ)^(-u)) :
    ∀ᶠ n : ℕ in atTop, SharedPureTrackerMargins c u δ n := by
  let ξ := fun n => paddedSpreadExponent (bookSupportCap (sharedUpperRoots c n) 4 (sharedUpperDepth n))
    (lowerCommonSteps n) n (lowerCommonM₀ n) (δ n) (lowerCommonEll n)
  have hη₀ : 0 ≤ sharedCutEta := sharedCutEta_lower_admissible.1.le
  have hη₁ : sharedCutEta ≤ 1/2 := by norm_num [sharedCutEta]
  have hθ₀ : 0 < sharedUpperTheta := by norm_num [sharedUpperTheta]
  have hCap := shared_upper_support_and_width hc
  have hRoot := shared_upper_root_envelope hc
  obtain ⟨hξ,_,_,_⟩ := lower_integer_cut_padding_rates (sharedUpperRoots c) sharedUpperDepth δ
    hu (by norm_num : (0:ℝ) ≤ 5) hRoot (hCap.mono fun _ hn => hn.1) hδ
  have hSmall := hξ.eventually_lt_const (show (0:ℝ)<1 by norm_num)
  have hDhi := eventual_const_rpow_absorption (c:=4) (a:=2*sharedCutEta) (b:=1)
    (by norm_num [sharedCutEta])
  have hCut := eventual_const_rpow_absorption (c:=32*Real.exp 1) (a:=2*sharedCutEta) (b:=sharedUpperTheta)
    (by norm_num [sharedUpperTheta,sharedCutEta])
  have hL := (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop)).eventually_ge_atTop (1:ℝ)
  have hBudget := ((log_nat_pow_div_rpow_zero 2 (show 0 < u/4 by linarith)).const_mul (300:ℝ))
  rw [mul_zero] at hBudget
  have hb := hBudget.eventually_lt_const (show (0:ℝ)<1 by norm_num)
  have hp0 := (tendsto_rpow_neg_atTop (show 0 < (1:ℝ)/2-sharedCutEta by norm_num [sharedCutEta])).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop)
  have hp1 := hp0.const_mul (2:ℝ)
  rw [mul_zero] at hp1
  have hP := hp1.eventually_lt_const (Real.exp_pos (-1))
  filter_upwards [hδ,hRoot,hSmall,hDhi,hCut,hL,hb,hP,shared_upper_depth_corridor,eventually_ge_atTop (12:ℕ)]
    with n hδn hr hξn hHi hCu hLn hBn hpN hDep hn
  have hn₀ : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn₁ : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  change (1:ℝ) ≤ Real.log (n:ℝ) at hLn
  obtain ⟨hPL,hPU,hDl,hDu⟩ := integer_cut_polynomial_corridor hη₀ hη₁ hn
  obtain ⟨hM,_,_⟩ := integer_cut_log_and_edges hη₀ hη₁ hn
  have hm : 0 < lowerCommonM₀ n-3*(lowerCommonSteps n:ℝ) := (Real.rpow_pos_of_pos hn₀ _).trans_le hM
  have hd : 1 ≤ lowerCommonD n := (Real.one_le_rpow hn₁ (by positivity)).trans hDl
  have he : 0 ≤ lowerCommonEll n := by unfold lowerCommonEll; positivity
  have hE₁ : δ n ≤ 1 := hδn.2.trans (Real.rpow_le_one_of_one_le_of_nonpos hn₁ (by linarith))
  have hd' : 0 < (sharedUpperHalfDepth n:ℝ) := (Real.rpow_pos_of_pos hn₀ _).trans_le hDep.1
  have hb' : 0 < (sharedUpperRows n:ℝ) := (by linarith : 0 < 2*lowerCommonD n).trans_le (Nat.le_ceil _)
  have hUp : lowerCommonD n ≤ 4*(n:ℝ)^(2*sharedCutEta) := by
    rw [← Real.rpow_mul_natCast hn₀.le,show sharedCutEta*(2:ℕ)=2*sharedCutEta by push_cast; ring] at hDu
    exact hDu
  have hdhi : lowerCommonD n ≤ (n:ℝ) := by simpa only [Real.rpow_one] using hUp.trans hHi
  have hdlo : (n:ℝ)^u ≤ lowerCommonD n :=
    (Real.rpow_le_rpow_of_exponent_le hn₁ (by linarith)).trans hDl
  have hRawCut : 8*Real.exp 1*lowerCommonD n ≤ (sharedUpperDepth n:ℝ) := by
    have hh := mul_le_mul_of_nonneg_left hUp (show 0 ≤ 8*Real.exp 1 from by positivity)
    have hN := hh.trans (show 8*Real.exp 1*(4*(n:ℝ)^(2*sharedCutEta)) ≤ (n:ℝ)^sharedUpperTheta
      from (by
        convert hCu using 1
        ring))
    have hDep' : (sharedUpperHalfDepth n:ℝ) ≤ (sharedUpperDepth n:ℝ) := by
      unfold sharedUpperDepth
      push_cast
      linarith
    exact hN.trans (hDep.1.trans hDep')
  have hPaid : ((sharedUpperRoots c n)^2+allowedRetainedBudget (sharedUpperRoots c n) 4:ℕ) ≤ (n:ℝ)^(u/4) := by
    let r : ℝ := sharedUpperRoots c n
    let z := Real.log (n:ℝ)
    have hR : 0 ≤ r := by unfold r; positivity
    have hr' : r+1 ≤ 5*z := hr
    have hR₂ := pow_le_pow_left₀ hR (show r ≤ 5*z by linarith) 2
    have hZ : 1 ≤ z := hLn
    have hz : z ≤ z^2 := by nlinarith [mul_nonneg (show 0 ≤ z by linarith) (show 0 ≤ z-1 by linarith)]
    have hQ : 300*z^2 ≤ (n:ℝ)^(u/4) := by
      have hh : (300*z^2)/((n:ℝ)^(u/4)) < 1 := by
        rw [mul_div_assoc]
        exact hBn
      simpa only [one_mul] using ((div_lt_iff₀ (Real.rpow_pos_of_pos hn₀ _)).mp hh).le
    refine le_trans ?_ hQ
    unfold allowedRetainedBudget
    push_cast
    change r^2+ (2+2*(23*(r+1))) ≤ 300*z^2
    nlinarith only [hR₂,hr',hz,hZ]
  have hpU : lowerCommonP n < Real.exp (-1) := by
    change 2*(n:ℝ)^(-((1:ℝ)/2-sharedCutEta)) < Real.exp (-1) at hpN
    rw [show -((1:ℝ)/2-sharedCutEta)=sharedCutEta-1/2 by ring,Real.rpow_sub hn₀,←mul_div_assoc] at hpN
    exact hPU.trans_lt hpN
  have hpL : 0 < lowerCommonP n := (Real.rpow_pos_of_pos hn₀ _).trans_le hPL
  have hm₀ : 0 < lowerCommonM₀ n := by linarith [Nat.cast_nonneg (α:=ℝ) (lowerCommonSteps n)]
  have hlg := Real.log_le_log hpL hpU.le
  change Real.log ((lowerCommonM₀ n-3*(lowerCommonSteps n:ℝ))/lowerCommonM₀ n) ≤ Real.log (Real.exp (-1)) at hlg
  rw [Real.log_div hm.ne' hm₀.ne',Real.log_exp] at hlg
  have hGap : 1 ≤ Real.log (lowerCommonM₀ n)-Real.log (lowerCommonM₀ n-3*(lowerCommonSteps n:ℝ)) := by linarith
  have hZ : 0 ≤ inducedSpreadLoss (bookSupportCap (sharedUpperRoots c n) 4 (sharedUpperDepth n))
      n (lowerCommonP n) (δ n) (lowerCommonEll n) :=
    inducedLoss_nonneg _ hn₀ hpL hδn.1 he
  have hξ' : ξ n < 1 := by
    have hh : ξ n ≤ (sharedUpperRoots c n+1:ℝ)*ξ n := by
      exact le_mul_of_one_le_left (paddedSpreadExponent_nonneg _ _ hn₀ hm hδn.1 he)
        (by linarith [Nat.cast_nonneg (α:=ℝ) (sharedUpperRoots c n)])
    exact hh.trans_lt hξn
  have hLo : inducedSpreadLoss (bookSupportCap (sharedUpperRoots c n) 4 (sharedUpperDepth n))
      n (lowerCommonP n) (δ n) (lowerCommonEll n) ≤ ξ n := by
    change _ ≤ inducedSpreadLoss _ _ _ _ _ *
      (Real.log (lowerCommonM₀ n)-Real.log (lowerCommonM₀ n-3*(lowerCommonSteps n:ℝ))) +
      3/(lowerCommonM₀ n-3*(lowerCommonSteps n:ℝ))
    exact (le_mul_of_one_le_right hZ hGap).trans (le_add_of_nonneg_right (by positivity))
  exact ⟨by unfold sharedUpperDepth; exact_mod_cast (by linarith : 0 < 2*(sharedUpperHalfDepth n:ℝ)),
    by exact_mod_cast hb',hdlo,hdhi,hδn.1,hδn.2,hE₁,hPaid,hRawCut,hm,he,hLo.trans hξ'.le⟩

end JSP960.BookJointSurvival.Timeline

