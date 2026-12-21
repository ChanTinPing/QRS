module

public import TrueFourCycleRestoreExcessRate
public import TrueFourCycleAdjacentOccupiedCellCount
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset JSP960.BookPrivateCavity.SameM JSP960.TerminalInvariants
noncomputable section

theorem restore_one_diagonal_extra_six {n : ℕ} (v : HigherOffTuple n) (F : Finset Edge)
    (h : distinctCycle v.1 v.2.1 v.2.2.1 v.2.2.2) (hChord : adjacentOccupiedInCell v F) :
    6 ≤ (F.card+1)+(univ\higherOffCellLive v F).card := by
  have h0 := adjacent_occupied_five_power_count v h F hChord ∅ (Finset.empty_subset _)
  rw [Finset.compl_empty] at h0
  omega

/-- Missing rim factors are kept before annealing. The excess factor adds
    precisely the sixth required power; no hostwise division by seed mass. -/
theorem restore_positive_extra_weighted_cell_rate {n : ℕ} (hn : 1≤n)
    (v : HigherOffTuple n) (F : Finset Edge)
    (h : distinctCycle v.1 v.2.1 v.2.2.1 v.2.2.2)
    (hChord : adjacentOccupiedInCell v F)
    (p b : ℝ) (hp : 0≤p) (hb : 0≤b)
    (hp' : p≤(n:ℝ)^(-49/100:ℝ)) (hb' : b≤(n:ℝ)^(-49/100:ℝ))
    (z : ℝ) (hz : z≤(n:ℝ)^(3/100:ℝ)*p^(F.card+1)) :
    b^((univ\higherOffCellLive v F).card)*z≤(n:ℝ)^(-291/100:ℝ) := by
  let m := (univ\higherOffCellLive v F).card
  let N := (n:ℝ)
  let q := N^(-49/100:ℝ)
  have hN1 : 1≤N := by dsimp [N]; exact_mod_cast hn
  have hN : 0<N := by linarith
  have hq : 0≤q := Real.rpow_nonneg hN.le _
  have hq1 : q≤1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 (by norm_num)
  have hSix : 6≤F.card+1+m := restore_one_diagonal_extra_six v F h hChord
  have hProd : p^(F.card+1)*b^m≤q^6 := by
    calc
      _ ≤ q^(F.card+1)*q^m := mul_le_mul (pow_le_pow_left₀ hp hp' _)
        (pow_le_pow_left₀ hb hb' _) (pow_nonneg hb _) (pow_nonneg hq _)
      _ = q^(F.card+1+m) := (pow_add _ _ _).symm
      _ ≤ _ := pow_le_pow_of_le_one hq hq1 hSix
  calc
    _ ≤ b^m*(N^(3/100:ℝ)*p^(F.card+1)) := mul_le_mul_of_nonneg_left hz (pow_nonneg hb _)
    _ = N^(3/100:ℝ)*(p^(F.card+1)*b^m) := by ring
    _ ≤ N^(3/100:ℝ)*q^6 := mul_le_mul_of_nonneg_left hProd (Real.rpow_nonneg hN.le _)
    _ = _ := by
      dsimp only [q]
      rw [←Real.rpow_natCast,←Real.rpow_mul hN.le,←Real.rpow_add hN]
      norm_num [N]

end
end JSP960.TrueFourCycle
