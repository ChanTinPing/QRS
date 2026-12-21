module

public import CriticalQueryActualLateNativePhysicalHoleScale
public import CriticalQueryActualLateNativeJointGate
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Filter JSP960.TerminalDegreeAdaptive JSP960.BookJointSurvival.Timeline
open JSP960.BookPrivateCavity.SameM
open scoped Topology
noncomputable section

set_option maxHeartbeats 1800000 in
theorem native_physical_closed_hole_rows (a ρ : ℝ) (ha : a<1)
    (hρ : 0<ρ) (hρU : ρ≤1) :
    ∀ᶠ n : ℕ in atTop, ∀ z : OriginalRank n, ∀ P : Finset (Fin n),
    let R := √(n:ℝ)
    let G := terminalSampleHost n z
    let H := residualClosedHole G univ P
    let d := forestActualMeanDegree H G
    nativeFIFOHostBad n (nativeFIFOCap n ((1-a)/4)) z=false → (P.card:ℝ)≤R^a →
    (n:ℝ)/2≤(H.card:ℝ) ∧ R/4≤d ∧
      ∀ x∈H,(1-ρ)*d≤forestHostDegree H (forestAdjMatrix G) x ∧
        forestHostDegree H (forestAdjMatrix G) x≤(1+ρ)*d := by
  let κ := ρ/8
  have hκ0 : 0<κ := by positivity
  have hκU : κ≤1/8 := by dsimp [κ]; linarith
  have ev := (native_sqrt_negative_power_tendsto ((a-1)/2) (by linarith)).eventually
    (eventually_le_nhds (show (0:ℝ)<κ/4 by positivity))
  filter_upwards [native_physical_closed_hole_scale a ha,ev,
    terminal_host_degree_radius_small κ hκ0,eventually_ge_atTop (1:ℕ)] with n hSize hPow hκ hn
  intro z P
  dsimp only
  intro hGate hP
  let R := √(n:ℝ)
  let G := terminalSampleHost n z
  let H := residualClosedHole G univ P
  let d := forestActualMeanDegree H G
  let b := nativeDegreeScale n
  let B := nativeFIFOCap n ((1-a)/4)
  obtain ⟨hG,_,hCodeg⟩ := native_fifo_host_gate_extract z hGate
  have hH := (hSize z P hG hP).1
  have hn0 : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hR : 0<R := Real.sqrt_pos.mpr hn0
  have hR1 : 1≤R := by
    have h1 : (1:ℝ)≤n := by exact_mod_cast hn
    simpa only [R,Real.sqrt_one] using Real.sqrt_le_sqrt h1
  have hH0 : 0<(H.card:ℝ) := by change (n:ℝ)/2≤(H.card:ℝ) at hH; linarith only [hH,hn0]
  have hbR : R/2≤b := by
    apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
    change (R/2)^2≤b^2
    rw [div_pow,show R^2=(n:ℝ) from Real.sq_sqrt hn0.le,show b^2=(n:ℝ)/2 from Real.sq_sqrt (by positivity)]
    nlinarith only [hn0]
  have hb0 : 0<b := (half_pos hR).trans_le hbR
  have hReg (v : Fin n) : (1-κ)*b≤degreeReal G v ∧ degreeReal G v≤(1+κ)*b := by
    have hv : ¬ terminalHostDegreeRadius n*b < |degreeReal G v-b| := by
      intro hc
      have ht : terminalHostDegreeBad n z=true := (t4ClassicalBit_iff _).mpr ⟨v,hc⟩
      simp [hG] at ht
    obtain ⟨hl,hu⟩ := abs_le.mp (not_lt.mp hv)
    have hh := mul_le_mul_of_nonneg_right hκ hb0.le
    constructor <;> linarith only [hl,hu,hh]
  have hBw : (B:ℝ)≤2*R^((1-a)/2) := by
    have he : R^((1-a)/2)=(n:ℝ)^((1-a)/4) := by
      rw [native_sqrt_power_to_population]
      congr 1
      ring
    have hB := Nat.ceil_lt_add_one (show 0≤(n:ℝ)^((1-a)/4) by positivity)
    change (B:ℝ)<_ at hB
    rw [←he] at hB
    have h1 := Real.one_le_rpow hR1 (show 0≤(1-a)/2 by linarith)
    linarith only [hB,h1]
  have hLoss : (P.card:ℝ)*(B:ℝ)≤κ*b := by
    have h1 := mul_le_mul hP hBw (Nat.cast_nonneg B) (Real.rpow_nonneg hR.le a)
    have he : R^a*(2*R^((1-a)/2))=2*(R^((a-1)/2)*R) := by
      calc
        _ = 2*(R^a*R^((1-a)/2)) := by ring
        _ = _ := by rw [←Real.rpow_add hR,←Real.rpow_add_one hR.ne']; congr 2; ring
    rw [he] at h1
    have hp := mul_le_mul_of_nonneg_right (show R^((a-1)/2)≤κ/4 from hPow) hR.le
    have h2 := mul_le_mul_of_nonneg_left hbR hκ0.le
    nlinarith only [h1,hp,h2]
  obtain ⟨hr,hLo,hHi⟩ := true_residual_mean_row_window G P B b κ
    (fun x y _=>hCodeg x y) hReg hLoss hH0
  have hdLo : R/4≤d := by
    have hm : (1/2:ℝ)≤1-2*κ := by linarith only [hκU]
    have h1 : b/2≤(1-2*κ)*b := by linarith only [mul_le_mul_of_nonneg_right hm hb0.le]
    exact (by linarith only [hbR] : R/4≤b/2).trans (h1.trans hLo)
  refine ⟨hH,hdLo,?_⟩
  intro x hx
  obtain ⟨hl,hu⟩ := hr x hx
  change (1-2*κ)*b≤forestHostDegree H (forestAdjMatrix G) x at hl
  change forestHostDegree H (forestAdjMatrix G) x≤(1+κ)*b at hu
  change (1-2*κ)*b≤d at hLo
  change d≤(1+κ)*b at hHi
  have h1 := mul_le_mul_of_nonneg_left hHi (show 0≤1-ρ by linarith)
  have h2 := mul_le_mul_of_nonneg_left hLo (show 0≤1+ρ by positivity)
  have hScaleL : (1-ρ)*(1+κ)≤1-2*κ := by
    have h := mul_nonneg hρ.le hκ0.le
    have he : ρ=8*κ := by dsimp [κ]; ring
    nlinarith only [h,he,hρ.le]
  have hScaleU : 1+κ≤(1+ρ)*(1-2*κ) := by
    have h := mul_le_mul_of_nonneg_left hκU hρ.le
    have he : ρ=8*κ := by dsimp [κ]; ring
    nlinarith only [h,he,hρ.le]
  have h3 := mul_le_mul_of_nonneg_right hScaleL hb0.le
  have h4 := mul_le_mul_of_nonneg_right hScaleU hb0.le
  exact ⟨by nlinarith only [h1,h3,hl],by nlinarith only [h2,h4,hu]⟩

#print axioms native_physical_closed_hole_rows
end
end JSP960.CriticalQuery.FixedSample
