module

public import TerminalDegreeActualCut
public import TerminalDegreeExplicitHostCaps
@[expose] public section

/-! Uniform terminal degrees, with a polynomial relative error and a
tail smaller than any prescribed power. -/
namespace JSP960.TerminalDegreeAdaptive
open Filter Finset JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.BookPrivateCavity
open JSP960.BookPrivateCavity.SameM JSP960.BookJointSurvival.Timeline JSP960.CodegreeMomentAssembly
open JSP960.BookSingleSurvival IntegerCut HistoryExpectation
open scoped Topology
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

def terminalUniformDegreeA : ℝ := canonicalBFLGamma/2

def terminalUniformDegreeExponent : ℝ := terminalUniformDegreeA/8

def nativeDegreeScale (n : ℕ) : ℝ := Real.sqrt ((n:ℝ)/2)

theorem terminalUniformDegreeExponent_pos : 0<terminalUniformDegreeExponent := by
  norm_num [terminalUniformDegreeExponent,terminalUniformDegreeA,canonicalBFLGamma,canonicalBFLM]

theorem native_degree_square_calibration {n D p : ℝ}
    (hn : 0<n) (hp : 0<p) (hD : D=n*p^2) (hD1 : 1≤D) :
    (1-D⁻¹)*Real.sqrt (n/2)≤n*p*benchmark D 1 ∧
      n*p*benchmark D 1≤Real.sqrt (n/2) := by
  let y := 1-D⁻¹
  let z := n*p*benchmark D 1
  let s := Real.sqrt (n/2)
  have hD0 : 0<D := by linarith
  have hs : 0≤s := Real.sqrt_nonneg _
  have hz : 0≤z := mul_nonneg (mul_nonneg hn.le hp.le) (benchmark_pos hD0.le (by norm_num)).le
  have hy0 : 0≤y := by
    have h := inv_anti₀ (show (0:ℝ)<1 by norm_num) hD1
    simp only [inv_one] at h
    exact sub_nonneg.mpr h
  have hy1 : y≤1 := sub_le_self _ (inv_nonneg.mpr hD0.le)
  have hS : s^2=n/2 := Real.sq_sqrt (by positivity)
  have hzSq : z^2=n*D/(1+2*D) := by
    have h := degree_benchmark_square hn hp hD
    simpa only [z,benchmark,degreePrivateBenchmark,mul_one] using h
  have hDen : 0<1+2*D := by linarith
  have hyq : y≤(2*D)/(1+2*D) := by
    have hInv := inv_anti₀ hD0 (show D≤1+2*D by linarith)
    calc
      y≤1-(1+2*D)⁻¹ := sub_le_sub_left hInv _
      _=_ := by
        field_simp
        ring
  constructor
  · change y*s≤z
    apply (sq_le_sq₀ (mul_nonneg hy0 hs) hz).mp
    rw [mul_pow,hS,hzSq]
    have hsq : y^2≤y := by nlinarith [mul_nonneg hy0 (sub_nonneg.mpr hy1)]
    calc
      y^2*(n/2)≤(2*D/(1+2*D))*(n/2) :=
        mul_le_mul_of_nonneg_right (hsq.trans hyq) (by positivity)
      _=_ := by ring
  · apply (sq_le_sq₀ hz hs).mp
    rw [hS,hzSq,div_le_iff₀ hDen]
    nlinarith

theorem native_degree_polynomial_windows {a : ℝ} (ha : 0<a)
    (haη : a≤sharedCutEta) (haΓ : a<canonicalBFLGamma) :
    ∀ᶠ n : ℕ in atTop,
      (1-8*(n:ℝ)^(-a/8))*nativeDegreeScale n≤nativeDegreeLowCut a n ∧
      nativeDegreeHighCut a n≤(1+8*(n:ℝ)^(-a/8))*nativeDegreeScale n := by
  have hη : 0<sharedCutEta := sharedCutEta_lower_admissible.1
  have hη' : sharedCutEta<1/2 := by norm_num [sharedCutEta]
  filter_upwards [eventually_ge_atTop (12:ℕ),native_degree_actual_cut_base,native_degree_delta_eventually ha]
    with n hn hb hδ'
  dsimp only at hb hδ'
  obtain ⟨hD,hp,_,hDp,_,_⟩ := hb
  let D := lowerCommonD n
  let p := t4CutP n
  let b := nativeDegreeScale n
  let g := benchmark D 1
  let δ := (n:ℝ)^(-a/8)
  let x := 2*(n:ℝ)^(-canonicalBFLError)
  let z := (n:ℝ)*p*g
  have hδ : 0≤δ := hδ'.1.le
  have hδ3 : δ≤1/3 := hδ'.2
  have hn0 : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hn1 : (1:ℝ)≤(n:ℝ) := by exact_mod_cast (show 1≤n by omega)
  have hb : 0≤b := Real.sqrt_nonneg _
  have hx : 0≤x := by dsimp [x]; positivity
  have hx2 : x≤2*δ := by
    have hE : -canonicalBFLError≤ -a/8 := by
      unfold canonicalBFLError
      linarith
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 hE) (by norm_num)
  have hInv : D⁻¹≤δ := by
    have hBD : (n:ℝ)^(2*sharedCutEta)≤D :=
      (integer_cut_polynomial_corridor hη.le hη'.le hn).2.2.1
    calc
      D⁻¹≤((n:ℝ)^(2*sharedCutEta))⁻¹ := inv_anti₀ (Real.rpow_pos_of_pos hn0 _) hBD
      _=(n:ℝ)^(-(2*sharedCutEta)) := (Real.rpow_neg hn0.le _).symm
      _≤δ := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  have hZ : (1-δ)*b≤z ∧ z≤b := by
    obtain ⟨hl,hu⟩ := native_degree_square_calibration hn0 hp hDp hD
    exact ⟨(mul_le_mul_of_nonneg_right (by linarith only [hInv] : 1-δ≤1-D⁻¹) hb).trans hl,hu⟩
  have hcoeffL : 1-8*δ≤(1-3*δ)*(1-x)*(1-δ) := by
    have h1 : 0≤1-3*δ := by linarith
    have h2 : 0≤1-δ := by linarith
    have h3 : 0≤1-2*δ := by linarith
    have hA : (1-3*δ)*(1-2*δ)≤(1-3*δ)*(1-x) :=
      mul_le_mul_of_nonneg_left (by linarith) h1
    have hB := mul_le_mul_of_nonneg_right hA h2
    have hP : 1-8*δ≤(1-3*δ)*(1-2*δ)*(1-δ) := by
      have hSq : 0≤δ^2*(11-6*δ) := mul_nonneg (sq_nonneg _) (by linarith)
      nlinarith only [hSq,hδ]
    exact hP.trans hB
  have hcoeffU : (1+3*δ)*(1+x)≤1+8*δ := by
    have hA : (1+3*δ)*(1+x)≤(1+3*δ)*(1+2*δ) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hB : 0≤δ*(1-3*δ) := mul_nonneg hδ (by linarith)
    exact hA.trans (by nlinarith only [hB,hδ])
  constructor
  · change (1-8*δ)*b≤(1-3*δ)*g*((1-x)*(n:ℝ)*p)
    calc
      _≤((1-3*δ)*(1-x)*(1-δ))*b := mul_le_mul_of_nonneg_right hcoeffL hb
      _=(1-3*δ)*(1-x)*((1-δ)*b) := by ring
      _≤(1-3*δ)*(1-x)*z := mul_le_mul_of_nonneg_left hZ.1
        (mul_nonneg (by linarith) (by linarith))
      _=_ := by unfold z; ring
  · change (1+3*δ)*g*((1+x)*(n:ℝ)*p)≤(1+8*δ)*b
    calc
      _=(1+3*δ)*(1+x)*z := by unfold z; ring
      _≤(1+3*δ)*(1+x)*b := mul_le_mul_of_nonneg_left hZ.2 (by positivity)
      _≤_ := mul_le_mul_of_nonneg_right hcoeffU hb

attribute [local irreducible] physicalCompleteOffers physicalCompleteGraph greedyMean nativeTerminalDegreeBad

set_option maxHeartbeats 900000 in
theorem native_terminal_uniform_degree_polynomial (k : ℝ) (hk : 0≤k) :
    ∀ᶠ n : ℕ in atTop,
      greedyMean (physicalCompleteOffers n)
        (fun G=>bit (nativeTerminalDegreeBad n
          ((1-8*(n:ℝ)^(-terminalUniformDegreeExponent))*nativeDegreeScale n)
          ((1+8*(n:ℝ)^(-terminalUniformDegreeExponent))*nativeDegreeScale n) G))
        (physicalCompleteGraph n).length (physicalCompleteGraph n) ≤ 2*(n:ℝ)^(-k) := by
  have ha : 0<terminalUniformDegreeA := by
    norm_num [terminalUniformDegreeA,canonicalBFLGamma,canonicalBFLM]
  have haη : terminalUniformDegreeA≤sharedCutEta := by
    norm_num [terminalUniformDegreeA,canonicalBFLGamma,canonicalBFLM,sharedCutEta]
  have haΓ : terminalUniformDegreeA<canonicalBFLGamma := by
    norm_num [terminalUniformDegreeA,canonicalBFLGamma,canonicalBFLM]
  have he : -terminalUniformDegreeExponent = -terminalUniformDegreeA/8 := by
    unfold terminalUniformDegreeExponent
    ring
  simp only [he]
  exact native_degree_uniform_terminal_window ha haη haΓ hk
    (fun n=>(1-8*(n:ℝ)^(-terminalUniformDegreeA/8))*nativeDegreeScale n)
    (fun n=>(1+8*(n:ℝ)^(-terminalUniformDegreeA/8))*nativeDegreeScale n)
    (native_degree_polynomial_windows ha haη haΓ)

#print axioms native_terminal_uniform_degree_polynomial
end
end JSP960.TerminalDegreeAdaptive
