module

public import TerminalEdgeMassNativePrefixGainGrid
public import BookPrivateCavitySameMStaticTrueDegreeGateHostMassGridScaledFourth
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Real Finset Filter JSP960.BookPrivateCavity JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.IntegerCut JSP960.BookJointSurvival.Timeline
open scoped BigOperators Topology
noncomputable section

theorem degree_gate_linear_gain_grid (n : ℕ) (hn : 12≤n)
    (c ν a : ℝ) (hc : 0≤c) (ha : 0≤a) (ha' : a≤1/10) :
    let N := (n:ℝ)
    let C := c*N^ν
    let p := sharedBFLp n
    let H := lowerCommonSteps n
    let J := actualCut (1/12-a/6) n
    (∑ i∈range J,C*N^(-a)/(N^2*(p i)^4))+
      (∑ i∈Ico J H,C*√N*(p i)^2)≤3*c*N^(5/4-a/2+ν:ℝ) := by
  intro N C p H J
  let m := (n.choose 2:ℝ)
  let β := -(5:ℝ)/12-a/6
  have h12 : 12≤N := by dsimp [N]; exact_mod_cast hn
  have hN : 0<N := by linarith
  have hm : 0<m := by dsimp [m]; exact_mod_cast Nat.choose_pos (show 2≤n by omega)
  have hm' : m≤N^2 := by
    unfold m N
    rw [Nat.cast_choose_two]
    nlinarith only [hN,sq_nonneg N]
  have hJH : J≤H := degree_gate_actual_cut_antitone (by omega) (by norm_num [sharedCutEta]; linarith)
  have hPJ : N^β≤p J ∧ p J≤2*N^β := by
    have hc := integer_cut_polynomial_corridor (eta:=(1/12-a/6:ℝ)) (by linarith) (by linarith) hn
    constructor
    · have hh := hc.1
      change N^(1/12-a/6-1/2:ℝ)≤p J at hh
      simpa only [show (1/12-a/6-1/2:ℝ)=β by unfold β; ring] using hh
    · have hh := hc.2.1
      change p J≤2*N^(1/12-a/6:ℝ)/N^(1/2:ℝ) at hh
      rwa [mul_div_assoc,←Real.rpow_sub hN,show (1/12-a/6-1/2:ℝ)=β by unfold β; ring] at hh
  have hPJ0 : 0<p J := (Real.rpow_pos_of_pos hN _).trans_le hPJ.1
  have hPH : 0<p H := native_degree_grid_p_pos hn le_rfl
  have hM (i : ℕ) (hi : 0<p i) : 0<m-3*(i:ℝ) := by
    simpa only [zero_mul] using (lt_div_iff₀ hm).mp hi
  have hC : 0≤C := by dsimp [C]; positivity
  have hMid := degree_gate_mass_grid_scaled_four m (C*N^(-a)/N^2) J hm (by positivity) (hM J hPJ0)
  have hMid' : (∑ i∈range J,C*N^(-a)/(N^2*(p i)^4))≤C*N^(-a)/(9*(p J)^3) := by
    have he (i : ℕ) : C*N^(-a)/(N^2*(p i)^4)=(C*N^(-a)/N^2)/(p i)^4 := by ring
    simp_rw [he]
    apply hMid.trans
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hm' (by positivity))
      (show 0≤9*(p J)^3 by positivity)).trans_eq ?_
    field_simp [hN.ne']
  have hTail := degree_gate_mass_grid_scaled_square_interval m (C*√N) J H hm (by positivity) hJH (hM H hPH).le
  have hTail' : (∑ i∈Ico J H,C*√N*(p i)^2)≤C*√N*N^2*(p J)^3/3 := by
    rw [sum_Ico_eq_sum_range]
    apply hTail.trans
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hm' (by positivity)) (pow_nonneg hPJ0.le 3)) (by norm_num)
  have hJ3lo : N^(3*β)≤(p J)^3 := by
    have H₀ := pow_le_pow_left₀ (Real.rpow_nonneg hN.le _) hPJ.1 3
    rwa [←Real.rpow_mul_natCast hN.le,show β*(3:ℕ)=3*β by norm_num; ring] at H₀
  have hJ3hi : (p J)^3≤8*N^(3*β) := by
    have H₀ := pow_le_pow_left₀ hPJ0.le hPJ.2 3
    rw [mul_pow,←Real.rpow_mul_natCast hN.le,show β*(3:ℕ)=3*β by norm_num; ring] at H₀
    norm_num at H₀ ⊢
    exact H₀
  have hMid'' : C*N^(-a)/(9*(p J)^3)≤(c/9)*N^(5/4-a/2+ν:ℝ) := by
    refine (div_le_div_of_nonneg_left (show 0≤C*N^(-a) by positivity)
      (show 0<9*N^(3*β) by positivity) (mul_le_mul_of_nonneg_left hJ3lo (by norm_num))).trans_eq ?_
    dsimp [C]
    calc
      _ = (c/9)*(N^(ν-a)/N^(3*β)) := by
        rw [show ν-a=ν+(-a) by ring,Real.rpow_add hN]; ring
      _ = _ := by rw [←Real.rpow_sub hN,show ν-a-3*β=5/4-a/2+ν by unfold β; ring]
  have hTail'' : C*√N*N^2*(p J)^3/3≤(8*c/3)*N^(5/4-a/2+ν:ℝ) := by
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hJ3hi (by positivity))
      (by norm_num : (0:ℝ)≤3)).trans_eq ?_
    rw [Real.sqrt_eq_rpow,←Real.rpow_natCast]
    dsimp [C]
    calc
      _=(8*c/3)*(N^ν*N^(1/2:ℝ)*N^(2:ℝ)*N^(3*β)) := by ring
      _=_ := by
        rw [←Real.rpow_add hN,←Real.rpow_add hN,←Real.rpow_add hN]
        congr 2
        unfold β
        ring
  exact (add_le_add (hMid'.trans hMid'') (hTail'.trans hTail'')).trans (by
    nlinarith only [mul_nonneg hc (Real.rpow_nonneg hN.le (5/4-a/2+ν:ℝ))])

#print axioms degree_gate_linear_gain_grid
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
