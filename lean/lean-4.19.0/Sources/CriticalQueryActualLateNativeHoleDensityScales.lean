module

public import CriticalQueryActualLateNativeHoleDensityInterface
public import CriticalQueryActualLateNativeProductionPrefix
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Filter Predictable Poissonization FIFO JSP960.BookJointSurvival.Timeline
open JSP960.TerminalDegreeAdaptive
open scoped Topology
noncomputable section

theorem native_terminal_spectral_scale_small (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ n : ℕ in atTop, √(nativeFIFOSpectralScale n)≤ε*√(n:ℝ) := by
  let b := -nativeFIFOSpectralEta/6
  have hb : b<0 := by dsimp [b]; linarith [nativeFIFOSpectralEta_pos]
  have ev := (tendsto_rpow_neg_atTop (neg_pos.mpr hb)).eventually
    (eventually_le_nhds (show (0:ℝ)<ε/4 by positivity))
  have ev' : ∀ᶠ n : ℕ in atTop, (n:ℝ)^b≤ε/4 := by
    simpa only [neg_neg] using tendsto_natCast_atTop_atTop.eventually ev
  filter_upwards [ev',eventually_ge_atTop (1:ℕ)] with n hs hn
  have hn0 : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hsq : ((n:ℝ)^(-nativeFIFOSpectralEta))^(1/3:ℝ)=((n:ℝ)^b)^2 := by
    rw [←Real.rpow_natCast, ←Real.rpow_mul hn0.le, ←Real.rpow_mul hn0.le]
    congr 1
    dsimp [b]
    norm_num
    ring
  have hd : (nativeDegreeScale n)^2=(n:ℝ)/2 := Real.sq_sqrt (by positivity)
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
  rw [Real.sq_sqrt (nativeFIFOSpectralScale_nonneg n),nativeFIFOSpectralScale,hd,hsq,
    mul_pow,Real.sq_sqrt hn0.le]
  have hp := (sq_le_sq₀ (Real.rpow_nonneg hn0.le b) (by positivity)).mpr hs
  have hq : (13/2:ℝ)*((n:ℝ)^b)^2≤ε^2 := by nlinarith only [hp,sq_nonneg ε]
  nlinarith only [mul_le_mul_of_nonneg_right hq hn0.le]

set_option maxHeartbeats 1900000 in
theorem native_terminal_hole_density_small
    (a η ε : ℝ) (hη : η/4<a) (hε : 0<ε) :
    ∀ᶠ n : ℕ in atTop,∀ z : OriginalRank n, ∀ K : Finset (Fin n), ∀ s : ℕ,
    let R := √(n:ℝ)
    let C := ((univ : Finset (Fin n))\K).card
    (n:ℝ)/2≤(K.card:ℝ) → (C:ℝ)≤4*R^(a+1) → (s:ℝ)≤2*R →
    nativeActualTerminalEnergy n z≤R^(3+η/4) → nativeFIFOSpectralBad n z=false →
    |(s:ℝ)*forestActualMeanDegree K (terminalSampleHost n z)/(K.card:ℝ)-
      (s:ℝ)*FixedRawHostWindow.mean (terminalSampleHost n z)/(n:ℝ)|≤ε*R^(a-1) := by
  have ev := (native_sqrt_negative_power_tendsto (η/8-a/2) (by linarith)).eventually
    (eventually_le_nhds (show (0:ℝ)<ε/64 by positivity))
  filter_upwards [ev,native_terminal_spectral_scale_small (ε/64) (by positivity),
    eventually_ge_atTop (1:ℕ)] with n hPow hSpect hn
  intro z K s
  dsimp only
  intro hK hC hS hU hSpectGate
  let R := √(n:ℝ)
  let C := (((univ : Finset (Fin n))\K).card:ℝ)
  let U := nativeActualTerminalEnergy n z
  let L := √(nativeFIFOSpectralScale n)
  have hnN : 0<n := by omega
  have hn0 : 0<(n:ℝ) := Nat.cast_pos.mpr hnN
  have hK0 : 0<(K.card:ℝ) := by linarith only [hK,hn0]
  have hR : 0<R := Real.sqrt_pos.mpr hn0
  have hR2 : R^2=(n:ℝ) := Real.sq_sqrt hn0.le
  have hCU : C*U≤4*R^(a+4+η/4) := by
    calc
      C*U ≤ C*R^(3+η/4) := mul_le_mul_of_nonneg_left hU (Nat.cast_nonneg _)
      _ ≤ (4*R^(a+1))*R^(3+η/4) := mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg hR.le _)
      _ = 4*R^(a+4+η/4) := by
        rw [mul_assoc,←Real.rpow_add hR]
        congr 2
        ring
  have hRoot : √(C*U)≤2*R^(a/2+2+η/8) := by
    calc
      √(C*U) ≤ √(4*R^(a+4+η/4)) := Real.sqrt_le_sqrt hCU
      _ = 2*R^(a/2+2+η/8) := by
        have h4 : √(4:ℝ)=2 := by norm_num
        rw [Real.sqrt_mul (by norm_num : (0:ℝ)≤4),h4,Real.sqrt_eq_rpow,
          ←Real.rpow_mul hR.le]
        congr 2
        ring
  have hL : 0≤L := Real.sqrt_nonneg _
  have hLC : L*C≤L*(4*R^(a+1)) := mul_le_mul_of_nonneg_left hC hL
  have hNum : 2*√(C*U)+L*C ≤ (ε/8)*R^(a+2) := by
    have hrw : R^(a/2+2+η/8)=R^(η/8-a/2)*R^(a+2) := by
      rw [←Real.rpow_add hR]
      congr 1
      ring
    have hlw : R*R^(a+1)=R^(a+2) := by
      calc
        R*R^(a+1)=R^(1:ℝ)*R^(a+1) := by rw [Real.rpow_one]
        _ = _ := by rw [←Real.rpow_add hR]; congr 1; ring
    have h1 := mul_le_mul_of_nonneg_right
      (show R^(η/8-a/2)≤ε/64 from hPow) (Real.rpow_nonneg hR.le (a+2))
    have h2 := mul_le_mul_of_nonneg_right (show L≤ε/64*R from hSpect)
      (Real.rpow_nonneg hR.le (a+1))
    rw [hrw] at hRoot
    rw [mul_assoc,hlw] at h2
    linarith only [hRoot,hLC,h1,h2]
  have hh := native_terminal_hole_density_interface n z K hnN (Nat.cast_pos.mp hK0) hSpectGate
  dsimp only at hh
  have hAbs : |(s:ℝ)*forestActualMeanDegree K (terminalSampleHost n z)/(K.card:ℝ)-
      (s:ℝ)*FixedRawHostWindow.mean (terminalSampleHost n z)/(n:ℝ)|=
      (s:ℝ)*|forestActualMeanDegree K (terminalSampleHost n z)/(K.card:ℝ)-
        FixedRawHostWindow.mean (terminalSampleHost n z)/(n:ℝ)| := by
    have he : (s:ℝ)*forestActualMeanDegree K (terminalSampleHost n z)/(K.card:ℝ)-
        (s:ℝ)*FixedRawHostWindow.mean (terminalSampleHost n z)/(n:ℝ)=
        (s:ℝ)*(forestActualMeanDegree K (terminalSampleHost n z)/(K.card:ℝ)-
          FixedRawHostWindow.mean (terminalSampleHost n z)/(n:ℝ)) := by ring
    rw [he,abs_mul,abs_of_nonneg (Nat.cast_nonneg s)]
  rw [hAbs]
  change _≤ε*R^(a-1)
  have hDen : R^4/4≤(K.card:ℝ)^2 := by
    have h := (sq_le_sq₀ (by positivity : 0≤(n:ℝ)/2) hK0.le).mpr hK
    calc
      R^4/4 = ((n:ℝ)/2)^2 := by rw [←hR2]; ring
      _ ≤ _ := h
  calc
    _ ≤ (s:ℝ)*((2*√(C*U)+L*C)/(K.card:ℝ)^2) :=
      mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _)
    _ ≤ (s:ℝ)*((ε/8*R^(a+2))/(K.card:ℝ)^2) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hNum (sq_nonneg _)) (Nat.cast_nonneg _)
    _ ≤ (s:ℝ)*((ε/8*R^(a+2))/(R^4/4)) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) (by positivity) hDen)
        (Nat.cast_nonneg _)
    _ ≤ (2*R)*((ε/8*R^(a+2))/(R^4/4)) := mul_le_mul_of_nonneg_right hS (by positivity)
    _ = ε*R^(a-1) := by
      have he : R^(a+2)=R^(a-1)*R^3 := by
        rw [←Real.rpow_natCast,←Real.rpow_add hR]
        congr 1
        push_cast
        ring
      rw [he]
      field_simp
      ring

#print axioms native_terminal_hole_density_small
end
end JSP960.CriticalQuery.FixedSample
