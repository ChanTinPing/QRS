module

public import CriticalQueryActualLatePhysicalPerronLabels
@[expose] public section

/-! The actual degree/codegree/operator good event allows a fixed
Perron depth uniformly for all physical labels. -/
namespace JSP960.CriticalQuery.FixedSample
open Filter Finset JSP960.TerminalDegreeAdaptive
open JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM JSP960.BookJointSurvival.Timeline
open scoped Topology
noncomputable section

theorem native_fifo_adjacency_factor_below_walk_mix
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (W : FixedRawHostWindow G) :
    3*√W.spectral/(FixedRawHostWindow.mean G)≤FixedRawHostWindow.ω G W := by
  let D := FixedRawHostWindow.mean G
  let x := Real.sqrt W.spectral/D
  have hV : 0≤terminalRelativeDegreeVariance G := by
    unfold terminalRelativeDegreeVariance forestUniformMean
    positivity
  have hD : 0<D := W.mean_pos
  have hx : 0≤x := by dsimp only [x]; positivity
  have hP : 0≤12*x^2+18*terminalRelativeDegreeVariance G := by positivity
  change 3*√W.spectral/D≤√(12*x^2+18*terminalRelativeDegreeVariance G)
  rw [mul_div_assoc]
  change 3*x≤_
  apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt hP]
  nlinarith only [sq_nonneg x,hV]

theorem native_fifo_fix_depth (M : ℝ) (hM : 0≤M) :
    ∃ s : ℕ, ∀ᶠ n : ℕ in atTop, ∀ z : OriginalRank n,
      terminalHostDegreeBad n z=false →
      ∀ W : FixedRawHostWindow (terminalSampleHost n z),
        W.spectral=nativeFIFOSpectralScale n →
        let D := FixedRawHostWindow.mean (terminalSampleHost n z)
        let L := Real.sqrt W.spectral
        let N := (n:ℝ)
        L≤D/6 ∧ ((3*L)/D)^s*√N≤1 ∧
          (∀ p : ℝ,0≤p→p*D≤2→(3*p*L)^s*√N≤N^(-M)) := by
  let ε := nativeFIFOMixExponent
  let ζ := ε/2
  have hε : 0<ε := nativeFIFOMixExponent_pos
  have hζ : 0<ζ := half_pos hε
  obtain ⟨s,hs⟩ := exists_nat_gt ((M+1)/ζ)
  have hSs : M+1<(s:ℝ)*ζ := (div_lt_iff₀ hζ).mp hs
  refine ⟨s,?_⟩
  have hAbs := eventual_const_rpow_absorption (c:=2) (show -ε < -ζ by change -ε < -(ε/2); linarith)
  have hSmall := eventual_const_rpow_absorption (c:=2) (show -ε < 0 by linarith)
  filter_upwards [eventually_ge_atTop (1:ℕ),native_fifo_window_mix_decay,hAbs,hSmall]
    with n hn hMix hT hSmall'
  intro z hD W hSp
  dsimp only
  let D := FixedRawHostWindow.mean (terminalSampleHost n z)
  let L := Real.sqrt W.spectral
  let N := (n:ℝ)
  have hN : 1≤N := by
    change (1:ℝ)≤(n:ℝ)
    exact_mod_cast hn
  have hN0 : 0<N := zero_lt_one.trans_le hN
  have hD0 : 0<D := W.mean_pos
  have hL : 0≤L := Real.sqrt_nonneg _
  have hω : 3*L/D≤N^(-ε) :=
    (native_fifo_adjacency_factor_below_walk_mix _ W).trans (hMix z hD W hSp)
  have hThin : L≤D/6 := by
    have hQ : N^(-ε)≤1/2 := by rw [Real.rpow_zero] at hSmall'; linarith only [hSmall']
    have h := (div_le_iff₀ hD0).mp (hω.trans hQ)
    linarith only [h]
  have h1 : 3*L/D≤N^(-ζ) := hω.trans (Real.rpow_le_rpow_of_exponent_le hN (by change -ε ≤ -(ε/2); linarith))
  have hGeneral {x : ℝ} (hx : 0≤x) (hx' : x≤N^(-ζ)) :
      x^s*√N≤N^(-M) := by
    calc
      _≤(N^(-ζ))^s*√N := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx hx' _) (Real.sqrt_nonneg _)
      _=N^((-ζ)*(s:ℝ)+1/2) := by
        rw [Real.sqrt_eq_rpow,←Real.rpow_mul_natCast hN0.le,←Real.rpow_add hN0]
      _≤_ := Real.rpow_le_rpow_of_exponent_le hN (by linarith only [hSs])
  refine ⟨hThin,(hGeneral (by positivity) h1).trans (Real.rpow_le_one_of_one_le_of_nonpos hN (neg_nonpos.mpr hM)),?_⟩
  intro p hp hpD
  have hLp : 3*p*L≤2*(3*L/D) := by
    have ha := mul_le_mul_of_nonneg_right hpD (show 0≤3*L/D by positivity)
    have hb : p*D*(3*L/D)=3*p*L := by field_simp; ring
    rwa [hb] at ha
  have hb := mul_le_mul_of_nonneg_left hω (show 0≤(2:ℝ) by norm_num)
  exact hGeneral (by positivity) (hLp.trans (hb.trans hT))

#print axioms native_fifo_fix_depth
end
end JSP960.CriticalQuery.FixedSample
