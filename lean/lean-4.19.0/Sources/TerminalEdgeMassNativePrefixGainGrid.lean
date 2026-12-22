module

public import TerminalEdgeMassNativePrefixGridScaledFifth
public import TerminalDegreeNativePredictorGridExtension
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Real Finset Filter JSP960.BookPrivateCavity JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.IntegerCut JSP960.BookJointSurvival.Timeline
open scoped BigOperators Topology
noncomputable section

def degreeGateScalarGainCut (n : ℕ) := BookSingleSurvival.IntegerCut.actualCut (1/14) n

theorem degree_gate_actual_cut_antitone {n : ℕ} (hn : 1≤n) {x y : ℝ} (hxy : x≤y) :
    BookSingleSurvival.IntegerCut.actualCut y n≤BookSingleSurvival.IntegerCut.actualCut x n := by
  unfold BookSingleSurvival.IntegerCut.actualCut chosenCut polynomialTarget
  apply Nat.floor_mono
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply sub_le_sub_left
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (sub_le_sub_right hxy _)

set_option maxHeartbeats 1600000 in
theorem degree_gate_scalar_gain_grid_sums (n : ℕ) (hn : 12≤n) (c ν : ℝ) (hc : 0≤c) :
    let N := (n:ℝ)
    let C := c*N^ν
    let p := sharedBFLp n
    let E := nativeDegreeGridEarly n
    let J := degreeGateScalarGainCut n
    let H := lowerCommonSteps n
    (∑ i∈range E,C/(N*√N*(p i)^3))+
      (∑ i∈Ico E J,C/(N^2*√N*(p i)^5))+
      (∑ i∈Ico J H,C*√N*(p i)^2) ≤ 4*c*N^(17/14+ν:ℝ) := by
  intro N C p E J H
  let m := (n.choose 2:ℝ)
  have h12 : 12≤N := by dsimp [N]; exact_mod_cast hn
  have hN : 0<N := by linarith
  have h1 : 1≤N := by linarith
  have hm : 0<m := by dsimp [m]; exact_mod_cast Nat.choose_pos (show 2≤n by omega)
  have hm' : m≤N^2 := by
    unfold m N
    rw [Nat.cast_choose_two]
    nlinarith only [hN,sq_nonneg N]
  have hC : 0≤C := by dsimp [C]; positivity
  have hPE : N^(-(5:ℝ)/14)≤p E := by
    have h := (integer_cut_polynomial_corridor (eta:=(1/7:ℝ)) (by norm_num) (by norm_num) hn).1
    change N^(1/7-1/2:ℝ)≤p E at h
    simpa only [show (1/7-1/2:ℝ)=-(5:ℝ)/14 by norm_num] using h
  have hPJ : N^(-(3:ℝ)/7)≤p J ∧ p J≤2*N^(-(3:ℝ)/7) := by
    -- The upper side is literally the same rounded physical fraction.
    constructor
    · have L := (integer_cut_polynomial_corridor (eta:=(1/14:ℝ)) (by norm_num) (by norm_num) hn).1
      change N^(1/14-1/2:ℝ)≤p J at L
      simpa only [show (1/14-1/2:ℝ)=-(3:ℝ)/7 by norm_num] using L
    · have U := (integer_cut_polynomial_corridor (eta:=(1/14:ℝ)) (by norm_num) (by norm_num) hn).2.1
      change p J≤2*N^(1/14:ℝ)/N^(1/2:ℝ) at U
      rwa [mul_div_assoc,←Real.rpow_sub hN,show (1/14-1/2:ℝ)=-(3:ℝ)/7 by norm_num] at U
  have hPH : 0<p H := native_degree_grid_p_pos hn le_rfl
  have hJE : E≤J := degree_gate_actual_cut_antitone (by omega) (by norm_num)
  have hJH : J≤H := degree_gate_actual_cut_antitone (by omega) (by norm_num [sharedCutEta])
  have hPE0 : 0<p E := (Real.rpow_pos_of_pos hN _).trans_le hPE
  have hPJ0 : 0<p J := (Real.rpow_pos_of_pos hN _).trans_le hPJ.1
  have hMass (i : ℕ) (hi : 0<p i) : 0<m-3*(i:ℝ) :=
    (by simpa only [zero_mul] using (lt_div_iff₀ hm).mp hi)
  have hRoot : √N=N^(1/2:ℝ) := Real.sqrt_eq_rpow N
  have hR2 := Real.sq_sqrt hN.le
  have hEarly := degree_gate_prefix_grid_scaled_early N m (C*√N) E hN hm hm'
    (by positivity) (hMass E hPE0)
  have hEarly' : (∑ i∈range E,C/(N*√N*(p i)^3))≤(C*√N)/(6*(p E)^2) := by
    have he (i : ℕ) : C/(N*√N*(p i)^3)=(C*√N)/(N^2*(p i)^3) := by
      have hs : 0<√N := by positivity
      by_cases hp : p i = 0
      · simp [hp]
      field_simp
      linear_combination C * (-hR2)
    simpa only [he] using! hEarly
  have hMid := degree_gate_mass_grid_scaled_five m (C/(N^2*√N)) J hm (by positivity) (hMass J hPJ0)
  have hMid' : (∑ i∈Ico E J,C/(N^2*√N*(p i)^5))≤C/(12*√N*(p J)^4) := by
    have hPos (i : ℕ) (hi : i∈range J) : 0≤C/(N^2*√N*(p i)^5) := by
      have hh := native_degree_grid_p_pos hn ((mem_range.mp hi).le.trans hJH)
      positivity
    refine (sum_le_sum_of_subset_of_nonneg (fun i hi=>mem_range.mpr (mem_Ico.mp hi).2)
      (fun i hi _=>hPos i hi)).trans ?_
    have hmEq (i : ℕ) : C/(N^2*√N*(p i)^5)=(C/(N^2*√N))/(p i)^5 := by ring
    simp_rw [hmEq]
    apply hMid.trans
    have h := mul_le_mul_of_nonneg_left hm' (show 0≤C/(N^2*√N) by positivity)
    refine (div_le_div_of_nonneg_right h (show 0≤12*(p J)^4 by positivity)).trans_eq ?_
    field_simp [hN.ne']
  have hLate := degree_gate_mass_grid_scaled_square_interval m (C*√N) J H hm
    (by positivity) hJH (hMass H hPH).le
  have hLate' : (∑ i∈Ico J H,C*√N*(p i)^2)≤C*√N*N^2*(p J)^3/3 := by
    rw [Finset.sum_Ico_eq_sum_range]
    apply hLate.trans
    have h := mul_le_mul_of_nonneg_left hm' (show 0≤C*√N by positivity)
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h (pow_nonneg hPJ0.le 3)) (by norm_num)
  have hPE2 : N^(-(5:ℝ)/7)≤(p E)^2 := by
    have h := pow_le_pow_left₀ (Real.rpow_nonneg hN.le _) hPE 2
    rw [←Real.rpow_mul_natCast hN.le,show -(5:ℝ)/14*(2:ℕ)=-(5:ℝ)/7 by norm_num] at h
    exact h
  have hPJ4 : N^(-(12:ℝ)/7)≤(p J)^4 := by
    have h := pow_le_pow_left₀ (Real.rpow_nonneg hN.le _) hPJ.1 4
    rw [←Real.rpow_mul_natCast hN.le,show -(3:ℝ)/7*(4:ℕ)=-(12:ℝ)/7 by norm_num] at h
    exact h
  have hPJ3 : (p J)^3≤8*N^(-(9:ℝ)/7) := by
    have h := pow_le_pow_left₀ hPJ0.le hPJ.2 3
    rw [mul_pow,←Real.rpow_mul_natCast hN.le,show -(3:ℝ)/7*(3:ℕ)=-(9:ℝ)/7 by norm_num] at h
    norm_num at h ⊢
    exact h
  have hES : (C*√N)/(6*(p E)^2)≤(c/6)*N^(17/14+ν:ℝ) := by
    refine (div_le_div_of_nonneg_left (show 0≤C*√N by positivity)
      (show 0<6*N^(-(5:ℝ)/7) by positivity)
      (mul_le_mul_of_nonneg_left hPE2 (by norm_num))).trans_eq ?_
    rw [hRoot]
    dsimp [C]
    calc
      _ = (c/6)*(N^(ν+1/2:ℝ)/N^(-(5:ℝ)/7)) := by rw [Real.rpow_add hN]; ring
      _ = _ := by rw [←Real.rpow_sub hN,show (ν+1/2-(-(5:ℝ)/7))=17/14+ν by ring]
  have hMS : C/(12*√N*(p J)^4)≤(c/12)*N^(17/14+ν:ℝ) := by
    refine (div_le_div_of_nonneg_left hC (show 0<12*√N*N^(-(12:ℝ)/7) by positivity)
      (mul_le_mul_of_nonneg_left hPJ4 (by positivity))).trans_eq ?_
    rw [hRoot]
    dsimp [C]
    calc
      _ = (c/12)*(N^ν/N^(1/2-(12:ℝ)/7)) := by
        rw [show (1/2-(12:ℝ)/7)=1/2+(-(12:ℝ)/7) by ring,Real.rpow_add hN]
        ring
      _ = _ := by rw [←Real.rpow_sub hN,show ν-(1/2-(12:ℝ)/7)=17/14+ν by ring]
  have hLS : C*√N*N^2*(p J)^3/3≤(8*c/3)*N^(17/14+ν:ℝ) := by
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hPJ3 (by positivity))
      (by norm_num : (0:ℝ)≤3)).trans_eq ?_
    rw [hRoot,←Real.rpow_natCast]
    dsimp [C]
    calc
      _=(8*c/3)*(N^ν*N^(1/2:ℝ)*N^(2:ℝ)*N^(-(9:ℝ)/7)) := by ring
      _=_ := by
        rw [←Real.rpow_add hN,←Real.rpow_add hN,←Real.rpow_add hN]
        congr 2
        norm_num; ring
  have hSum := add_le_add (add_le_add (hEarly'.trans hES) (hMid'.trans hMS)) (hLate'.trans hLS)
  exact hSum.trans (by nlinarith only [mul_nonneg hc (Real.rpow_nonneg hN.le (17/14+ν:ℝ))])

#print axioms degree_gate_scalar_gain_grid_sums

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
