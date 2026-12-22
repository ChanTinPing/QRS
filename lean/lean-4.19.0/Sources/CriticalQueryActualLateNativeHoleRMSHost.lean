module

public import CriticalQueryActualLateNativeHoleGramDiagonal
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset Filter Predictable Poissonization FIFO JSP960.BookJointSurvival.Timeline
open JSP960.TerminalDegreeAdaptive BookSingleSurvival GlobalRankLaw HistoryExpectation CodegreeMomentAssembly
open scoped Topology Classical
noncomputable section

set_option maxHeartbeats 2000000 in
theorem native_hole_rms_host_ledger (ε : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ z : OriginalRank n,
    let R := √(n:ℝ)
    let G := terminalSampleHost n z
    let D := FixedRawHostWindow.mean G
    terminalHostDegreeBad n z=false → terminalHostSignedGramBad n ε z=false →
    (∀ x y,codegreeOff G x y≤(n:ℝ)^(1/2000:ℝ)) →
    nativeActualTerminalEnergy n z≤R^(3+nativeCriticalEnergyTolerance (159/200)/4) →
    ∃ Δ B : ℕ, R/2≤D ∧ (∀ x,(neighbors G x).card≤Δ) ∧
      (∀ x y,x≠y→(hostHits G x (neighbors G y)).card≤B) ∧
      (∀ x,residualColumnGram (residualMeanCenteredCodegree G) x x≤R^(201/100:ℝ)) ∧
      (∀ x y,x≠y → residualColumnGram (residualMeanCenteredCodegree G) x y≤ε*R^2) ∧
      (B:ℝ)≤R^(1/200:ℝ) ∧ (Δ:ℝ)≤R^(101/100:ℝ) ∧
      (∑ x,(degreeReal G x-D)^2)≤R^(301/100:ℝ) := by
  have hA := eventual_const_rpow_absorption (c:=5) (a:=(2+2/1000:ℝ)/2)
    (b:=(201/100:ℝ)/2) (by norm_num)
  have hB := eventual_const_rpow_absorption (c:=2) (a:=(1/1000:ℝ)/2) (b:=(1/200:ℝ)/2) (by norm_num)
  have hDelta := eventual_const_rpow_absorption (c:=3) (a:=(1:ℝ)/2) (b:=(101/100:ℝ)/2) (by norm_num)
  filter_upwards [hA,hB,hDelta,terminal_host_degree_radius_small (1/32) (by norm_num),
      eventually_ge_atTop (1:ℕ)] with n hA hB hDelta hκ hn
  intro z
  dsimp only
  intro hG hGram hCode hE
  let R := √(n:ℝ)
  let G := terminalSampleHost n z
  let D := FixedRawHostWindow.mean G
  have hnN : 0<n := by omega
  have hn0 : 0<(n:ℝ) := Nat.cast_pos.mpr hnN
  have hR : 0<R := Real.sqrt_pos.mpr hn0
  have hR1 : 1≤R := by
    have hh : (1:ℝ)≤n := by exact_mod_cast hn
    simpa only [R,Real.sqrt_one] using Real.sqrt_le_sqrt hh
  have hR2 : R^2=(n:ℝ) := Real.sq_sqrt hn0.le
  have hD := native_tuned_mean_slack n z hnN hG hκ
  change (2/3:ℝ)*R≤D ∧ D≤(3/4:ℝ)*R at hD
  have hDeg (x : Fin n) : degreeReal G x≤2*R := by
    have hM := (terminal_host_degree_gate_extract hnN z hG (hκ.trans (by norm_num))).2.2.2.1
    have hd := (hM x).2
    change degreeReal G x≤2*D at hd
    linarith only [hd,hD.2,hR]
  let B0 := R^(1/1000:ℝ)
  have hb0 : 1≤B0 := Real.one_le_rpow hR1 (by norm_num)
  have hCo (x y : Fin n) (hxy : x≠y) : residualRawTwoWalks G x y≤B0 := by
    have h := hCode x y
    rw [codegreeOff,ite_eq_right hxy] at h
    change ((hostHits G x (neighbors G y)).card:ℝ)≤B0
    unfold B0 R
    rw [native_sqrt_power_to_population]
    convert h using 2; norm_num
  have hGram' (x y : Fin n) (hxy : x≠y) :
      residualColumnGram (residualMeanCenteredCodegree G) x y≤ε*R^2 := by
    rw [hR2]
    apply (le_abs_self _).trans
    apply le_of_not_gt
    intro he
    have hh : terminalHostSignedGramBad n ε z=true := (JSP960.BookPrivateCavity.SameM.t4ClassicalBit_iff _).mpr ⟨x,y,hxy,he⟩
    simp [hGram] at hh
  refine ⟨⌈2*R⌉₊,⌈B0⌉₊,by linarith only [hD.1,hR],?_,?_,?_,hGram',?_,?_,?_⟩
  · intro x
    have hh := (hDeg x).trans (Nat.le_ceil (2*R))
    change ((neighbors G x).card:ℝ)≤(⌈2*R⌉₊:ℝ) at hh
    exact_mod_cast hh
  · intro x y hxy
    have hh := (hCo x y hxy).trans (Nat.le_ceil B0)
    change ((hostHits G x (neighbors G y)).card:ℝ)≤(⌈B0⌉₊:ℝ) at hh
    exact_mod_cast hh
  · intro x
    let : Nonempty (Fin n) := ⟨x⟩
    apply (forest_gram_diagonal_from_off_cap G x (2*R) B0 (hDeg x) (fun y hy=>hCo y x hy)).trans
    have hC : 5*R^(2+2/1000:ℝ)≤R^(201/100:ℝ) := by
      unfold R
      rw [native_sqrt_power_to_population,native_sqrt_power_to_population]
      exact hA
    have hrp : R^(2+2/1000:ℝ)=R^2*B0^2 := by
      unfold B0
      rw [Real.rpow_add hR,Real.rpow_two]
      congr 1
      rw [←Real.rpow_mul_natCast hR.le]
      norm_num
    have hnR : (Fintype.card (Fin n):ℝ)=R^2 := by simp [hR2]
    change _≤R^(201/100:ℝ)
    rw [hnR]
    rw [hrp] at hC
    nlinarith only [hC, mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1) hb0 2) (sq_nonneg R)]
  · have hC : 2*B0≤R^(1/200:ℝ) := by
      unfold B0 R
      rwa [native_sqrt_power_to_population,native_sqrt_power_to_population]
    have hh : (⌈B0⌉₊:ℝ)<B0+1 := Nat.ceil_lt_add_one (by positivity)
    linarith only [hC,hh,hb0]
  · have hC : 3*R≤R^(101/100:ℝ) := by
      conv_lhs => rw [←Real.rpow_one R]
      unfold R
      rwa [native_sqrt_power_to_population,native_sqrt_power_to_population]
    have hh : (⌈2*R⌉₊:ℝ)<2*R+1 := Nat.ceil_lt_add_one (by positivity)
    linarith only [hC,hh,hR1]
  · have hη : nativeCriticalEnergyTolerance (159/200)≤1/1000 := min_le_left _ _
    change (euclid (fun x=>degreeReal G x-D))^2≤_ at hE
    unfold euclid at hE
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _=>sq_nonneg _)] at hE
    exact hE.trans (Real.rpow_le_rpow_of_exponent_le hR1 (by linarith))

#print axioms native_hole_rms_host_ledger
end
end JSP960.CriticalQuery.FixedSample
