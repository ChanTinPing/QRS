module

public import CriticalQueryActualLateNativeNominalDensityTV
public import TerminalDegreeNativeTerminalEdgePolynomialTail
@[expose] public section

/-! The scalar density replacement error keeps the factor given by the
actual number of sampled labels, instead of bounding that number by the
maximal critical width. -/
namespace JSP960.CriticalQuery.FixedSample
open Real Finset Filter Predictable Poissonization Reference
open JSP960.TerminalDegreeAdaptive JSP960.BookJointSurvival.Timeline JSP960.CodegreeMomentAssembly
open scoped Classical Topology
noncomputable section

set_option maxHeartbeats 1700000 in
theorem native_nominal_density_debt_with_width (n k : ℕ) (D : ℝ) (hn : 64≤n) :
    let p := D/((n:ℝ)-1)
    let q := nativeNominalQ n
    √((k.choose 2:ℝ)*(p-q)^2/(q*(1-q)))≤
      4*(k:ℝ)*|D-nativeDegreeScale n| *(n:ℝ)^(-(3/4):ℝ) := by
  let N := (n:ℝ)
  let R := √N
  let d := D-nativeDegreeScale n
  let p := D/(N-1)
  let q := nativeNominalQ n
  have hN : (64:ℝ)≤N := by unfold N; exact_mod_cast hn
  have hN0 : 0<N := by linarith only [hN]
  have hN1 : 0<N-1 := by linarith only [hN]
  have hR0 : 0<R := Real.sqrt_pos.mpr hN0
  obtain ⟨hQL,hQU⟩ := native_nominal_q_corridor n hn
  change 1/(2*R)≤q at hQL
  change q≤1/2 at hQU
  have hQ0 : 0<q := (by positivity : 0<1/(2*R)).trans_le hQL
  have hq : 1/(4*R)≤q*(1-q) := by
    have h := mul_le_mul hQL (show (1:ℝ)/2≤1-q by linarith) (by norm_num) hQ0.le
    convert h using 1; ring
  have hDiv : |p-q|≤2*|d|/N := by
    have heq : p-q=d/(N-1) := by unfold p q nativeNominalQ d N; ring
    rw [heq,abs_div,abs_of_pos hN1]
    have h := div_le_div_of_nonneg_left (abs_nonneg d) (half_pos hN0) (show N/2≤N-1 by linarith)
    convert h using 1; ring
  have hChoose : (k.choose 2:ℝ)≤(k:ℝ)^2 := by exact_mod_cast Nat.choose_le_pow k 2
  have hSq : (p-q)^2≤(2*|d|/N)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hDiv 2
  have hPos : 0<1/(4*R) := by positivity
  have hd : (k.choose 2:ℝ)*(p-q)^2/(q*(1-q))≤16*(k:ℝ)^2*d^2*R/N^2 := by
    calc
      _ ≤ (k:ℝ)^2*(2*|d|/N)^2/(1/(4*R)) := by
        refine (div_le_div_of_nonneg_right (mul_le_mul hChoose hSq (sq_nonneg _) (sq_nonneg _))
          (hPos.le.trans hq)).trans ?_
        exact div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hPos hq
      _ = _ := by
        rw [div_pow,mul_pow,sq_abs]
        field_simp [hR0.ne']; ring
  have hPow : N^(-(3/4):ℝ)=√R/N := by
    rw [show -(3/4:ℝ)=1/4-1 by norm_num,Real.rpow_sub hN0,Real.rpow_one]
    unfold R
    rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,←Real.rpow_mul hN0.le]
    norm_num
  change √((k.choose 2:ℝ)*(p-q)^2/(q*(1-q)))≤4*(k:ℝ)*|d| *N^(-(3/4):ℝ)
  rw [hPow]
  apply (Real.sqrt_le_sqrt hd).trans_eq
  apply Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity) |>.mpr
  rw [mul_pow,mul_pow,mul_pow,div_pow,sq_abs,Real.sq_sqrt hR0.le]
  ring

theorem native_actual_mean_bias_polynomial (n : ℕ) (hn : 0<n) (z : OriginalRank n)
    (hZ : BookPrivateCavity.SameM.DegreeEnergy.nativeActualEdgePolynomialBad n z=false) :
    |FixedRawHostWindow.mean (terminalSampleHost n z)-nativeDegreeScale n|≤
      6*(n:ℝ)^(1/4+1/81920:ℝ) := by
  let N := (n:ℝ)
  let D := FixedRawHostWindow.mean (terminalSampleHost n z)
  let S := nativeDegreeScale n
  let M := nativeActualTerminalEdges n z
  have hN : 0<N := by unfold N; exact_mod_cast hn
  have hD : N*D=2*M := native_terminal_mean_degree_times_n n hn z
  have hAbs : N*|D-S|=2*|M-N*S/2| := by
    rw [←abs_of_pos hN,←abs_mul,abs_of_pos hN,mul_sub,hD,
      show 2*M-N*S=2*(M-N*S/2) by ring,abs_mul]
    norm_num
  have hM : |M-N*S/2|≤3*N^(5/4+1/81920:ℝ) := by
    simpa only [BookPrivateCavity.SameM.DegreeEnergy.nativeActualEdgePolynomialBad,
      decide_eq_false_iff_not,not_lt,M,N,S] using hZ
  change |D-S|≤6*N^(1/4+1/81920:ℝ)
  apply (mul_le_mul_iff_right₀ hN).mp
  rw [hAbs,show N*(6*N^(1/4+1/81920:ℝ))=6*N^(5/4+1/81920:ℝ) by
    calc
      _=6*(N^(1:ℝ)*N^(1/4+1/81920:ℝ)) := by rw [Real.rpow_one]; ring
      _=_ := by rw [←Real.rpow_add hN]; norm_num]
  linarith only [hM]

#print axioms native_nominal_density_debt_with_width
#print axioms native_actual_mean_bias_polynomial
end
end JSP960.CriticalQuery.FixedSample

