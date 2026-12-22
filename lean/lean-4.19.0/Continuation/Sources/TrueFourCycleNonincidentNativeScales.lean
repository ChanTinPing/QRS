module

public import TrueFourCycleNonincidentFullDepthBudget
public import TrueFourCycleSharedPaddedCorridor
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.BookJointSurvival JSP960.BookSingleSurvival.IntegerCut JSP960.BookPrivateCavity
open JSP960.BookJointSurvival.Timeline Filter
noncomputable section

theorem eventual_nonincident_native_scales
    (δ : ℕ→ℝ) {u : ℝ} (hu : 0<u)
    (hδ : ∀ᶠ n : ℕ in atTop,0≤δ n ∧ δ n≤(n:ℝ)^(-u)) :
    ∀ᶠ n : ℕ in atTop,
      let N := (n:ℝ)
      let k := nativeTerminalDepth n
      let cap := nativeTerminalWidth n
      let D := lowerCommonD n
      let p := paddedPrefixDensity cap (lowerCommonSteps n) N (lowerCommonM₀ n) (δ n) (lowerCommonEll n)
      0≤p ∧ p≤1 ∧ 1≤N*p^2 ∧ N*p^2≤(11/10:ℝ)*D ∧
      p≤3*N^(-(1:ℝ)/2+sharedCutEta) ∧
      ((k+4:ℕ):ℝ)≤N^(1/8000:ℝ) ∧ (1+2*D)≤N^(1/8000:ℝ) := by
  have hDecay := ((tendsto_rpow_neg_atTop
    (show 0<(1:ℝ)/2-sharedCutEta by norm_num [sharedCutEta])).comp
      (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ=>(n:ℝ)) atTop atTop)).const_mul 3
  rw [mul_zero] at hDecay
  have hD := hDecay.eventually_le_const (show (0:ℝ)<1 by norm_num)
  have hkHi := ((tendsto_rpow_atTop (show 0<nativeTerminalTheta by norm_num [nativeTerminalTheta])).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ=>(n:ℝ)) atTop atTop)).eventually_ge_atTop (3:ℝ)
  filter_upwards [eventually_shared_c4_padded_corridor δ hu hδ,native_terminal_integer_bounds,
    hδ,hD,hkHi,eventually_ge_atTop (12:ℕ)] with n H hInt hδn hSmall hK hn
  intro N k cap D p
  have hN : 0<N := by dsimp [N]; exact_mod_cast (show 0<n by omega)
  obtain ⟨_,hDU,_,_,_,_,_,hCap,hKu,hDu⟩ := hInt
  obtain ⟨_,hl,hu⟩ := H cap hCap
  obtain ⟨hm,_,_⟩ := integer_cut_log_and_edges sharedCutEta_lower_admissible.1.le
    (show sharedCutEta≤(1:ℝ)/2 by norm_num [sharedCutEta]) hn
  have hm' : 0<lowerCommonM₀ n-3*(lowerCommonSteps n:ℝ) :=
    (Real.rpow_pos_of_pos hN _).trans_le hm
  have hm₀ : 0<lowerCommonM₀ n := by linarith [Nat.cast_nonneg (α:=ℝ) (lowerCommonSteps n)]
  have hBase : 0<lowerCommonP n := div_pos hm' hm₀
  have he0 : 0≤lowerCommonEll n := by unfold lowerCommonEll; positivity
  have hLoss : 0 ≤ inducedSpreadLoss cap N (lowerCommonP n) (δ n) (lowerCommonEll n) :=
    inducedLoss_nonneg cap hN hBase hδn.1 he0
  have hLog : 0≤Real.log (lowerCommonM₀ n)-Real.log (lowerCommonM₀ n-3*(lowerCommonSteps n:ℝ)) := by
    apply sub_nonneg.mpr
    exact Real.log_le_log hm' (by linarith [Nat.cast_nonneg (α:=ℝ) (lowerCommonSteps n)])
  have hExp : 0≤paddedSpreadExponent cap (lowerCommonSteps n) N (lowerCommonM₀ n) (δ n) (lowerCommonEll n) :=
    add_nonneg (mul_nonneg hLoss hLog) (by positivity)
  have hPB : lowerCommonP n≤p := by
    change lowerCommonP n≤lowerCommonP n*Real.exp _
    exact le_mul_of_one_le_right hBase.le (Real.one_le_exp hExp)
  have hp : 0≤p := hBase.le.trans hPB
  have hLo : 1≤N*p^2 := by
    have hd : D≤N*p^2 := by
      change N*(lowerCommonP n)^2≤N*p^2
      gcongr
    linarith
  let q := N^(-(1:ℝ)/2+sharedCutEta)
  have hq := Real.rpow_nonneg hN.le (-(1:ℝ)/2+sharedCutEta)
  have hCandidate : N*(3*q)^2 = 9*N^(2*sharedCutEta) := by
    have hq2 : q^2=N^(-1+2*sharedCutEta) := by
      dsimp [q]
      rw [←Real.rpow_mul_natCast hN.le]
      congr 1
      push_cast
      ring
    rw [mul_pow,hq2]
    calc
      N*(3^2*N^(-1+2*sharedCutEta)) = 9*(N^((1:ℝ))*N^(-1+2*sharedCutEta)) := by
        rw [Real.rpow_one]
        ring
      _ = _ := by rw [←Real.rpow_add hN]; congr 2; ring
  have hP2 : p^2≤(3*q)^2 := by
    apply (mul_le_mul_iff_right₀ hN).mp
    rw [hCandidate]
    exact hu.trans ((mul_le_mul_of_nonneg_left hDU (by norm_num)).trans
      (by linarith [Real.rpow_nonneg hN.le (2*sharedCutEta)]))
  have hPhi : p≤3*N^(-(1:ℝ)/2+sharedCutEta) := by
    change p≤3*q
    exact le_of_sq_le_sq hP2 (mul_nonneg (by norm_num) hq)
  have hP1 : p≤1 := hPhi.trans (by
    simpa only [Function.comp_def,show -(1/2-sharedCutEta)= -(1:ℝ)/2+sharedCutEta by ring] using hSmall)
  have hk3 : 3≤k := by
    exact_mod_cast hK.trans (Nat.le_ceil ((n:ℝ)^nativeTerminalTheta))
  refine ⟨hp,hP1,hLo,hu,hPhi,?_,hDu⟩
  have hh : ((k:ℕ):ℝ)+4≤2*(k:ℝ)+1 := by
    have hk : (3:ℝ)≤(k:ℝ) := by exact_mod_cast hk3
    linarith
  push_cast
  exact hh.trans hKu

end
end JSP960.TrueFourCycle
