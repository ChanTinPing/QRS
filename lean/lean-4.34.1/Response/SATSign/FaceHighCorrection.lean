module

public import Response.SATSign.FaceHighMoments
@[expose] public section

namespace Response.SATSign
open Finset

variable {ι κ : Type*} [Fintype ι]

/-- Exact remainder of an affine row map followed by a sum of squares.
The offset and any centering of the row cancel in the quadratic part. -/
theorem highAffineSquares (I : Finset κ) (W : κ→ι→ℝ) (b : κ→ℝ) (Y y : ι→ℝ) :
    let R := fun j=>∑ i,W j i*(y i-Y i)
    let A := fun v j=>b j+∑ i,W j i*v i
    (∑ j∈I,((A y j)^2-(A Y j)^2-2*A Y j*R j))=∑ j∈I,(R j)^2 := by
  dsimp only
  apply Finset.sum_congr rfl
  intro j _
  rw [show (∑ i,W j i*(y i-Y i)) = (∑ i,W j i*y i)-(∑ i,W j i*Y i) by
    simp only [mul_sub,sum_sub_distrib]]
  ring

/-- A checked two-coordinate Schur witness feeds the actual signed tangent.
The feasibility input is consumed only through the sign of the
correction; there is no need to build or trust a numeric Schur complement. -/
theorem highScore_corrected_tangent {B B₀ Cut Cut₀ B₁ Cut₁ β γ η loss δ₀ δ₁ a₀ a₁ : ℝ}
    {J₀₀ J₀₁ J₁₁ : ℝ} (hβ : 0≤β) (hγ : 0≤γ) (hη : 0≤η)
    (hCut : Cut≤0) (hx : |δ₀|≤a₀) (hy : |δ₁|≤a₁)
    (hrem : (B-B₀-B₁)-β*γ*(Cut-Cut₀-Cut₁)≤ -η*loss)
    (hJ : J₀₀*δ₀^2+2*J₀₁*δ₀*δ₁+J₁₁*δ₁^2≤loss) :
    B≤B₀-β*γ*Cut₀+(B₁-β*γ*Cut₁)+
      η*(max (-J₀₀) 0*a₀^2+2* |J₀₁| *a₀*a₁+max (-J₁₁) 0*a₁^2) := by
  have hs := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hβ hγ) hCut
  have hr := mul_le_mul_of_nonpos_left hJ (neg_nonpos.2 hη)
  have hC := highTwoCoordinate_charge hη hx hy (J₀₀:=J₀₀) (J₀₁:=J₀₁) (J₁₁:=J₁₁)
  linarith only [hs,hrem,hr,hC]

end Response.SATSign
