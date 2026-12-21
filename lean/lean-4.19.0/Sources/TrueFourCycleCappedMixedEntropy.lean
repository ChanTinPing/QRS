module

public import TrueFourCycleActualMixedCappedGeometry
public import TrueFourCycleStampedSeries
@[expose] public section

/-! Counting mixed first-crossing support codes. The q selected extras
only cost a fixed polynomial in the ordinary strip length. One extra
n counts the newborn label, while the two physical newborn spokes
in the support contribute p^2 in the annealed bound. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open scoped BigOperators

abbrev CappedMixedShape (n r b j k C J : ℕ) :=
  CappedShapeCode n r b j k C × (Fin b → Fin J)

theorem capped_mixed_shape_entropy (n r b j k q C J : ℕ) (hjk : j+k = q) :
    Fintype.card (CappedMixedShape n r b j k C J) ≤
      (27^3*n*J)^b * (n*27^C*(r+q+1)^C*2^(2*q+C+1)) *
        (r+q+1+b)^(2*q+C+1) := by
  rw [Fintype.card_prod,capped_shape_code_card,Fintype.card_fun]
  simp only [Fintype.card_fin]
  let R := r+q+1
  let K := 2*(R+b)
  have hK : 1 ≤ K := by dsimp [K,R]; omega
  have hR : r+j+1 ≤ R := by dsimp [R]; omega
  have hA : 2*r+b ≤ K := by dsimp [K,R]; omega
  have hB : r+2*b+j+1 ≤ K := by dsimp [K,R]; omega
  have hC : r+2*b+j ≤ K := by omega
  have hPow : (2*r+b)^(2*j+k) ≤ K^(2*q) :=
    (Nat.pow_le_pow_left hA _).trans (Nat.pow_le_pow_right hK (by omega))
  calc
    _ ≤ 27^(3*b+C)*n^(b+1)*R^C*K^(2*q)*K^C*K*J^b := by
      gcongr
    _ = _ := by
      dsimp [K]
      rw [pow_add 27,pow_mul 27,pow_succ n]
      rw [show 2*q+C+1 = (2*q+C)+1 by omega]
      simp only [mul_pow,pow_add,pow_one]
      dsimp [R]
      ring

end JSP960.TrueFourCycle
