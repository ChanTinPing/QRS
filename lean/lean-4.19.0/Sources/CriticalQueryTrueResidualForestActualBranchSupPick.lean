module

public import CriticalQueryTrueResidualForestActualBranchAndCount
@[expose] public section
namespace JSP960.CriticalQuery.Predictable
open Finset
noncomputable section

/-- Sup messages can be paid using a finite deterministic mixing
length. The uniform tilt is not required at the faster RMS rate. -/
theorem forest_branch_sup_pick_budget (η T ω N D : ℝ) (b k : ℕ)
    (hη : 0≤η) (hT : 0≤T) (hTb : T≤1/4) (hExp : Real.exp T≤2)
    (hTiny : 40*T^2≤η)
    (hTail : Real.sqrt (4*N/D-1)*Real.sqrt ((ω^2)^k*((b:ℝ)^(k+1))^2)≤1/2) :
    let S := ∑ j∈range (k+1),(2:ℝ)^j*(b:ℝ)^j
    let U := 8*S*η
    let E := 2*η+2*(Real.exp T*T^2)+4*(T+Real.exp T*T^2)^2
    (∑ j∈range (k+1),(2:ℝ)^j*((b:ℝ)^j*E))+
      Real.sqrt (4*N/D-1)*Real.sqrt ((ω^2)^k*((b:ℝ)^(k+1)*U)^2)≤U := by
  dsimp only
  let S := ∑ j∈range (k+1),(2:ℝ)^j*(b:ℝ)^j
  let U := 8*S*η
  let E := 2*η+2*(Real.exp T*T^2)+4*(T+Real.exp T*T^2)^2
  have hS : 0≤S := by unfold S; positivity
  have hU : 0≤U := by unfold U; positivity
  have he : Real.exp T*T^2≤2*T^2 := mul_le_mul_of_nonneg_right hExp (sq_nonneg T)
  have hTT : T+Real.exp T*T^2≤2*T := by
    nlinarith only [he,mul_le_mul_of_nonneg_right hTb hT,hT]
  have hTT0 : 0≤T+Real.exp T*T^2 := by positivity
  have hE : E≤3*η := by
    have hn := pow_le_pow_left₀ hTT0 hTT 2
    unfold E
    nlinarith only [hn,he,hTiny,sq_nonneg T]
  change (∑ j∈range (k+1),(2:ℝ)^j*((b:ℝ)^j*E))+
      Real.sqrt (4*N/D-1)*Real.sqrt ((ω^2)^k*((b:ℝ)^(k+1)*U)^2)≤U
  have hSum : (∑ j∈range (k+1),(2:ℝ)^j*((b:ℝ)^j*E))≤S*(3*η) := by
    simp_rw [←mul_assoc]
    rw [←sum_mul]
    exact (mul_le_mul_of_nonneg_left hE hS).trans_eq (by ring)
  have hSplit : ((ω^2)^k*((b:ℝ)^(k+1)*U)^2)=((ω^2)^k*((b:ℝ)^(k+1))^2)*U^2 := by ring
  rw [hSplit,Real.sqrt_mul (show 0≤(ω^2)^k*((b:ℝ)^(k+1))^2 by positivity),Real.sqrt_sq hU,←mul_assoc]
  have hRest := mul_le_mul_of_nonneg_right hTail hU
  unfold U at hRest ⊢
  nlinarith only [hSum,hRest,mul_nonneg hS hη]

end
end JSP960.CriticalQuery.Predictable

