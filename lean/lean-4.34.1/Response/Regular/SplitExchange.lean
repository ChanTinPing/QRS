module

public import Response.Regular.SplitMatrix
@[expose] public section

open Matrix Finset
open scoped Matrix
noncomputable section
namespace Response.Regular.Split
variable {X I J K L : Type} [Fintype X] [Fintype I] [Fintype J] [Fintype K] [Fintype L]
    [DecidableEq X] [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq L]

theorem exchange (size : Fintype.card I = Fintype.card X)
    (U : Matrix I X ℝ) (V : Matrix X I ℝ) :
    (U*V).det = (V*U).det := by
  let e := Fintype.equivOfCardEq size
  rw [← det_submatrix_equiv_self e (V*U),submatrix_mul V U e (Equiv.refl I) e
    (Equiv.refl I).bijective,det_mul_comm]
  change _ = (U.submatrix id e * V.submatrix e id).det
  rw [submatrix_mul_equiv,submatrix_id_id]

theorem gram (size : Fintype.card I = Fintype.card X) (W : Matrix I X ℝ)
    (P : Matrix X X ℝ) (E : Matrix X I ℝ) (uni : (E*Eᴴ).det = 1) :
    (W*P*Wᴴ).det = (W*E).det^2 * P.det := by
  have sq : (W*E).det^2 = (Wᴴ*W).det := by
    calc
      _ = ((W*E)*(W*E)ᴴ).det := by rw [det_mul,det_conjTranspose,star_trivial,sq]
      _ = _ := by
        rw [conjTranspose_mul,← Matrix.mul_assoc,exchange size _ Wᴴ,← Matrix.mul_assoc,
          ← Matrix.mul_assoc,Matrix.mul_assoc,det_mul,uni,mul_one]
  rw [sq,exchange size _ Wᴴ,← Matrix.mul_assoc,det_mul]

end Response.Regular.Split
