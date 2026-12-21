module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostStrongPrefixGuard
public import TerminalDegreeNativePredictorGridExtension
@[expose] public section

/-! Source-only. Exact finite reciprocal telescoping on the integer
accepted-mass grid; no approximate ODE or redefined cut. -/
namespace JSP960.TrueFourCycle
open Finset JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.BookJointSurvival.Timeline JSP960.RemovalTerminalLaw
open scoped BigOperators
noncomputable section

theorem ordinary_reciprocal_affine_grid (N d : ℝ) (hN : 0<N) (hd : 0<d)
    (H : ℕ) (p : ℕ→ℝ) (hp : ∀ i≤H,0<p i)
    (hStep : ∀ i<H,p (i+1)=p i-d) :
    (∑ i∈Finset.range H,(N*(p i)^2)⁻¹) ≤ ((p H)⁻¹-(p 0)⁻¹)/(N*d) := by
  calc
    _ ≤ ∑ i∈Finset.range H,((p (i+1))⁻¹-(p i)⁻¹)/(N*d) := by
      apply sum_le_sum
      intro i hi
      have hI := mem_range.mp hi
      have h₁ := hp i hI.le
      have h₂ := hp (i+1) (by omega)
      have hP : p (i+1)≤p i := by linarith only [hStep i hI,hd]
      calc
        (N*(p i)^2)⁻¹ ≤ (N*p i*p (i+1))⁻¹ :=
          inv_anti₀ (by positivity) (by
            rw [pow_two,←mul_assoc]
            exact mul_le_mul_of_nonneg_left hP (mul_nonneg hN.le h₁.le))
        _ = _ := by
          field_simp [hN.ne',hd.ne',h₁.ne',h₂.ne']
          rw [hStep i hI]
          ring
    _ = _ := by rw [←sum_div,Finset.sum_range_sub (fun i => (p i)⁻¹)]

theorem ordinary_actual_grid_inverse_sum (n : ℕ) (hn : 12≤n) :
    (∑ i∈Finset.range (lowerCommonSteps n),(sharedBFLD n i)⁻¹) ≤
      ((sharedBFLp n (lowerCommonSteps n))⁻¹-(sharedBFLp n 0)⁻¹)/
        ((n:ℝ)*(3/(n.choose 2:ℝ))) := by
  have hN : (0:ℝ)<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hm : (0:ℝ)<(n.choose 2:ℝ) := by exact_mod_cast Nat.choose_pos (show 2≤n by omega)
  apply ordinary_reciprocal_affine_grid (n:ℝ) (3/(n.choose 2:ℝ)) hN (by positivity)
    (lowerCommonSteps n) (sharedBFLp n) (fun i hi=>native_degree_grid_p_pos hn hi)
  intro i _
  unfold sharedBFLp bflNoiseDensity
  push_cast
  rw [←sub_div]
  congr 1
  ring

#print axioms ordinary_reciprocal_affine_grid
#print axioms ordinary_actual_grid_inverse_sum
end
end JSP960.TrueFourCycle
