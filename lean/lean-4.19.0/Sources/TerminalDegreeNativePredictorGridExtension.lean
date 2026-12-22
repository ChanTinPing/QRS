module

public import TerminalDegreeNativePredictorGridBudget
@[expose] public section

set_option maxRecDepth 10000

/-! Positive extension of the physical drift schedule off the
accepted-index window. The positive predictable weights required by
the finite stopped Hilbert-space argument do not constrain artificial
indices beyond the stop. -/
namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.BookPrivateCavity JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.IntegerCut JSP960.BookJointSurvival.Timeline
open scoped BigOperators
noncomputable section

def nativeDegreeGridDriftExtended (n i : ℕ) (C : ℝ) : ℝ :=
  if i<lowerCommonSteps n then nativeDegreeGridDrift n i C else 1

theorem native_degree_grid_p_pos {n i : ℕ} (hn : 12≤n) (hi : i≤lowerCommonSteps n) :
    0<sharedBFLp n i := by
  let M := (n.choose 2:ℝ)
  let H := lowerCommonSteps n
  have hm : 0<M := by unfold M; exact_mod_cast Nat.choose_pos (by omega : 2≤n)
  have hN : 0<(n:ℝ) := by exact_mod_cast (by omega : 0<n)
  have h := (integer_cut_polynomial_corridor
    (show 0≤sharedCutEta by norm_num [sharedCutEta])
    (show sharedCutEta≤1/2 by norm_num [sharedCutEta]) hn).1
  have hH : 0<((M-3*(H:ℝ))/M) := (Real.rpow_pos_of_pos hN _).trans_le h
  have hH' : 0<M-3*(H:ℝ) := by simpa only [zero_mul] using (lt_div_iff₀ hm).mp hH
  change 0<(M-3*(i:ℝ))/M
  apply div_pos _ hm
  have hi' : (i:ℝ)≤H := by exact_mod_cast hi
  linarith only [hH',hi']

theorem native_degree_grid_noise_nonneg (n i : ℕ) (C : ℝ) (hC : 0≤C) :
    0≤nativeDegreeGridNoise n i C :=
  div_nonneg hC (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))

private theorem native_grid_late_quotient_pos {W y p C a : ℝ}
    (hW : 0 < W) (hy : 0 < y) (hp : 0 < p) (hC : 0 < C) :
    0 < C * √(W * y ^ a) / (y * √(√y) * p) :=
  div_pos (mul_pos hC (Real.sqrt_pos.mpr (mul_pos hW (Real.rpow_pos_of_pos hy a))))
    (mul_pos (mul_pos hy (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hy))) hp)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem native_degree_grid_drift_extended_pos {n : ℕ} (hn : 12≤n) (C : ℝ) (hC : 0<C) (i : ℕ) :
    0<nativeDegreeGridDriftExtended n i C := by
  by_cases hi : i<lowerCommonSteps n
  · rw [nativeDegreeGridDriftExtended,ite_eq_left hi,nativeDegreeGridDrift]
    have hp := native_degree_grid_p_pos hn hi.le
    have hN : 0<(n:ℝ) := by exact_mod_cast (by omega : 0<n)
    by_cases he : i<nativeDegreeGridEarly n
    · rw [ite_eq_left he]
      exact div_pos hC (mul_pos (pow_pos hN _) (pow_pos hp _))
    · rw [ite_eq_right he]
      unfold nativeDegreeGridStripe
      generalize canonicalBFLM = M
      have hW : 0 < bflSignedWeight M 1 0 := by
        unfold bflSignedWeight
        exact pow_pos (by norm_num : 0 < (3 : ℝ)) _



      exact native_grid_late_quotient_pos hW hN hp hC












  · simp [nativeDegreeGridDriftExtended,hi]

theorem native_degree_grid_drift_extended_sum (n : ℕ) (C : ℝ) :
    (∑ i∈range (lowerCommonSteps n),nativeDegreeGridDriftExtended n i C)=
      ∑ i∈range (lowerCommonSteps n),nativeDegreeGridDrift n i C := by
  apply sum_congr rfl
  intro i hi
  exact ite_eq_left (mem_range.mp hi)

#print axioms native_degree_grid_drift_extended_pos
#print axioms native_degree_grid_drift_extended_sum
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

