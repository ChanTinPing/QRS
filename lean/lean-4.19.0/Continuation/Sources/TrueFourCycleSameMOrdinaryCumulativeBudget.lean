module

public import TrueFourCycleSameMOrdinaryJumpActual
public import BookPrivateCavitySameMStaticTrueDegreeGateHostPhysicalDriftBudget
public import BookPrivateCavitySameMStaticTrueDegreeGateSectorL2
@[expose] public section

/-! Source-only exact accepted-grid cumulative Taylor and innovation
costs. The only stochastic input of the output is the one-sided
predictable debit derived from signed ordinary sectors. -/
namespace JSP960.TrueFourCycle
open Finset Real Filter JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookSingleSurvival.JointRankLaw
open JSP960.BookSingleSurvival.RankPermutation JSP960.CodegreeMomentAssembly
open scoped Classical Topology BigOperators
noncomputable section

theorem ordinary_actual_inverse_grid_budget (n : ℕ) (hn : 12≤n) :
    (∑ i∈range (lowerCommonSteps n),(sharedBFLD n i)⁻¹)≤(n:ℝ)^(3/2-sharedCutEta) := by
  let N := (n:ℝ)
  let H := lowerCommonSteps n
  let M := (n.choose 2:ℝ)
  let p := sharedBFLp n
  let D := sharedBFLD n H
  have hN : 0<N := by change (0:ℝ)<(n:ℝ); exact_mod_cast (show 0<n by omega)
  have hM : 0<M := by change (0:ℝ)<(n.choose 2:ℝ); exact_mod_cast Nat.choose_pos (show 2≤n by omega)
  have hp : 0<p H := native_degree_grid_p_pos hn le_rfl
  have hP0 : p 0=1 := by simp [p,sharedBFLp,bflNoiseDensity,M,hM.ne']
  have hM' : M≤N^2 := by
    unfold M N
    rw [Nat.cast_choose_two]
    nlinarith only [mul_nonneg hN.le (by linarith only [hN] : 0≤(n:ℝ)+1)]
  have hSq : √D=√N*p H := by
    change √(N*(p H)^2)=√N*p H
    rw [Real.sqrt_mul hN.le,Real.sqrt_sq hp.le]
  have hD : N^(2*sharedCutEta)≤D := by
    have C := wheel_integerCut_corridor hn (show 0≤sharedCutEta by norm_num [sharedCutEta])
      (show sharedCutEta≤1/2 by norm_num [sharedCutEta]) H le_rfl
    exact C.2.2.1
  have hLower : N^sharedCutEta≤√D := by
    refine (Real.le_sqrt (Real.rpow_nonneg hN.le _) ((Real.rpow_nonneg hN.le _).trans hD)).mpr ?_
    rw [←Real.rpow_mul_natCast hN.le]
    simpa [mul_comm (2:ℝ) sharedCutEta] using hD
  have hInv : (p H)⁻¹≤√N*(N^sharedCutEta)⁻¹ := by
    have hId : (p H)⁻¹=√N*(√D)⁻¹ := by
      rw [hSq,mul_inv]
      field_simp [hp.ne',(Real.sqrt_pos.2 hN).ne']
    rw [hId]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (Real.rpow_pos_of_pos hN _) hLower) (Real.sqrt_nonneg _)
  refine (ordinary_actual_grid_inverse_sum n hn).trans ?_
  change ((p H)⁻¹-(p 0)⁻¹)/(N*(3/M))≤_
  rw [hP0,inv_one]
  have hCoeff : 1/(N*(3/M))≤N := by
    apply (div_le_iff₀ (by positivity : 0<N*(3/M))).mpr
    have hh : (1:ℝ)≤3*N^2/M := (le_div_iff₀ hM).mpr (by nlinarith only [hM',sq_nonneg N])
    convert hh using 1
    ring
  calc
    _ ≤ (p H)⁻¹/(N*(3/M)) :=
      div_le_div_of_nonneg_right (sub_le_self _ zero_le_one) (by positivity)
    _ = (p H)⁻¹*(1/(N*(3/M))) := by ring
    _ ≤ (√N*(N^sharedCutEta)⁻¹)*N :=
      mul_le_mul hInv hCoeff (by positivity) (by positivity)
    _ = _ := by
      change √N*(N^sharedCutEta)⁻¹*N=N^(3/2-sharedCutEta)
      rw [Real.sqrt_eq_rpow,←Real.rpow_neg hN.le]
      calc
        _ = (N^(1/2:ℝ)*N^(-sharedCutEta))*N^(1:ℝ) := by rw [Real.rpow_one]
        _ = _ := by rw [←Real.rpow_add hN,←Real.rpow_add hN]; congr 1; ring

def ordinaryNativeTaylorCost (n : ℕ) (v : ℝ) (i : ℕ) : ℝ :=
  384*((n:ℝ)^(16*v))^4/sharedBFLD n i

def ordinaryNativeBracketCost (n : ℕ) (v : ℝ) (i : ℕ) : ℝ :=
  4194304*((n:ℝ)^(16*v))^8*(n:ℝ)/sharedBFLD n i

theorem ordinary_actual_cumulative_cost (n : ℕ) (hn : 12≤n) (v : ℝ) :
    (∑ i∈range (lowerCommonSteps n),ordinaryNativeTaylorCost n v i)≤384*(n:ℝ)^(3/2-sharedCutEta+64*v) ∧
    (∑ i∈range (lowerCommonSteps n),ordinaryNativeBracketCost n v i)≤
      4194304*(n:ℝ)^(5/2-sharedCutEta+128*v) := by
  let N := (n:ℝ)
  have hN : 0<N := by change (0:ℝ)<(n:ℝ); exact_mod_cast (show 0<n by omega)
  have hPow4 : (N^(16*v))^4=N^(64*v) := by
    rw [←Real.rpow_mul_natCast hN.le]
    congr 1
    push_cast
    ring
  have hPow8 : (N^(16*v))^8=N^(128*v) := by
    rw [←Real.rpow_mul_natCast hN.le]
    congr 1
    push_cast
    ring
  have hGrid := ordinary_actual_inverse_grid_budget n hn
  unfold ordinaryNativeTaylorCost ordinaryNativeBracketCost
  simp_rw [div_eq_mul_inv,←Finset.mul_sum]
  refine ⟨?_,?_⟩
  · refine (mul_le_mul_of_nonneg_left hGrid (by positivity)).trans_eq ?_
    change 384*(N^(16*v))^4*N^(3/2-sharedCutEta)=_
    rw [hPow4,mul_assoc,←Real.rpow_add hN]
    congr 2
    ring
  · refine (mul_le_mul_of_nonneg_left hGrid (by positivity)).trans_eq ?_
    change 4194304*(N^(16*v))^8*N*N^(3/2-sharedCutEta)=_
    rw [hPow8]
    calc
      _ = 4194304*(N^(128*v)*(N^(1:ℝ)*N^(3/2-sharedCutEta))) := by rw [Real.rpow_one]; ring
      _ = _ := by rw [←Real.rpow_add hN,←Real.rpow_add hN]; congr 2; ring

#print axioms ordinary_actual_inverse_grid_budget
#print axioms ordinary_actual_cumulative_cost
end
end JSP960.TrueFourCycle
