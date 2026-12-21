module

public import CriticalQueryActualLateNativeSignedInputs
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Filter JSP960.BookJointSurvival.Timeline
open scoped Topology
noncomputable section

set_option linter.unnecessarySeqFocus false in
theorem native_fifo_signed_tests_in_small_power (η : ℝ) (hη : 0<η) (s : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ z : OriginalRank n,
      ∀ W : FixedRawHostWindow (terminalSampleHost n z),
      ∀ H : NativeSignedFIFOData z W s 2,
      let R := √(n:ℝ)
      (W.B:ℝ)≤R^(η/2) → (W.B:ℝ)≤R →
      ∃ b e A : ℝ,0<b ∧ b≤R^η ∧ 0≤e ∧ e≤R^(-2:ℝ) ∧ 0≤A ∧ A≤R^η ∧
        (∀ x y,|finitePotential (terminalSampleHost n z) ((W.r:ℝ)/(n:ℝ))
          (codegreeResidual (terminalSampleHost n z) H.φ x) s y|≤b) ∧
        (∀ x y,|(hostStep (terminalSampleHost n z) ((W.r:ℝ)/(n:ℝ)))^[s]
          (codegreeResidual (terminalSampleHost n z) H.φ x) y|≤e) ∧
        (∀ y,|coeff (fun x=>codegreeOff (terminalSampleHost n z) x y) H.φ|≤A) := by
  let C : ℝ := 2*(2^s+2:ℝ)
  let A : ℝ := 12*(2^s+2:ℝ)
  let L := ∑ i∈range s,(4:ℝ)^i
  let H₀ := (2+6*C^2)*(1+L)
  have hAbs := eventual_const_rpow_absorption (c:=H₀) (show (η/2)/2<η/2 by linarith)
  have hAs := eventual_const_rpow_absorption (c:=A) (show 0<η/2 by positivity)
  have hLow := eventual_const_rpow_absorption (c:=6*C^2) (show (0:ℝ)<1/2 by norm_num)
  filter_upwards [hAbs,hAs,hLow,eventually_ge_atTop (4:ℕ)] with n hAbs hAs hLow hn
  intro z W H
  dsimp only
  intro hB hBR
  let R := √(n:ℝ)
  let F := (W.B:ℝ)+6*C^2
  let b := (1+F)*(1+L)
  let e := ((n:ℝ)^(-2:ℝ))*F
  have hn0 : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hR : 2≤R := by
    have h := Real.sqrt_le_sqrt (show (4:ℝ)≤n by exact_mod_cast hn)
    have h4 : √(4:ℝ)=2 := by convert Real.sqrt_sq (show 0≤(2:ℝ) by norm_num) using 1; norm_num
    rwa [h4] at h
  have hR0 : 0<R := by linarith
  have hR1 : 1≤R := by linarith
  have hRS : R^2=(n:ℝ) := Real.sq_sqrt hn0.le
  have hRP (c : ℝ) : R^c=(n:ℝ)^(c/2) := by
    unfold R
    rw [Real.sqrt_eq_rpow,←Real.rpow_mul hn0.le]
    congr 1; ring
  have hL : 0≤L := by unfold L; positivity
  have hF : 0≤F := by unfold F; positivity
  have hb : 0<b := by unfold b; positivity
  have hA : 0≤A := by unfold A; positivity
  have hBase : 1≤R^(η/2) := Real.one_le_rpow hR1 (by positivity)
  have hF' : 1+F≤(2+6*C^2)*R^(η/2) := by
    unfold F
    have hh := mul_le_mul_of_nonneg_left hBase (show 0≤1+6*C^2 by positivity)
    change (W.B:ℝ)≤R^(η/2) at hB
    nlinarith only [hB,hh]
  have hb' : b≤R^η := by
    have hh := mul_le_mul_of_nonneg_right hF' (show 0≤1+L by positivity)
    have heq : (2+6*C^2)*R^(η/2)*(1+L)=H₀*R^(η/2) := by unfold H₀; ring
    rw [heq] at hh
    change b≤H₀*R^(η/2) at hh
    rw [hRP] at hh ⊢
    exact hh.trans hAbs
  have hA' : A≤R^η := by rw [hRP]; simpa only [Real.rpow_zero,mul_one] using hAs
  have hLow' : 6*C^2≤R := by
    change 6*C^2≤√(n:ℝ)
    rw [Real.sqrt_eq_rpow]
    simpa only [Real.rpow_zero,mul_one] using hLow
  have hFN : F≤(n:ℝ) := by
    have hR2 : 2*R≤R^2 := by nlinarith only [mul_le_mul_of_nonneg_right hR hR0.le]
    unfold F
    change (W.B:ℝ)≤R at hBR
    linarith only [hBR,hLow',hR2,hRS]
  have he : e≤R^(-2:ℝ) := by
    have hh := mul_le_mul_of_nonneg_left hFN (Real.rpow_nonneg hn0.le (-2))
    calc
      e≤(n:ℝ)^(-2:ℝ)*(n:ℝ) := hh
      _= (n:ℝ)^(-1:ℝ) := by
        nth_rw 2 [←Real.rpow_one (n:ℝ)]
        rw [←Real.rpow_add hn0]
        norm_num
      _=R^(-2:ℝ) := by rw [hRP]; norm_num
  have hPot : F*L≤b := by unfold b; nlinarith only [hF,hL]
  exact ⟨b,e,A,hb,hb',by unfold e; positivity,he,hA,hA',
    fun x y=>(H.potential x y).trans hPot, H.remainder,H.coefficient⟩

#print axioms native_fifo_signed_tests_in_small_power
end
end JSP960.CriticalQuery.FixedSample
