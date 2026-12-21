module

public import Response.SATSign.FaceHighCommonRows
@[expose] public section

namespace Response.SATSign
open Set Finset MeasureTheory

/-- A down-rounded nonnegative target row need not itself stay
nonnegative; only a symmetric error aperture is paid before squaring. -/
theorem highTrimmed_square {B L e H K : ℝ} (_hL : 0≤L) (_he : 0≤e) (hH : 0<H)
    (hK : H≤K) (hl : -e≤B) (hu : B≤L) :
    (B^2-e^2)/K≤L^2/H := by
  have hD : 0<K := hH.trans_le hK
  have hB : B^2-e^2≤L^2 := by
    by_cases h : 0≤B
    · nlinarith only [pow_le_pow_left₀ h hu 2,sq_nonneg e]
    · nlinarith only [pow_le_pow_left₀ (neg_nonneg.2 (le_of_not_ge h)) (neg_le.2 hl) 2,sq_nonneg L]
  exact (div_le_div_of_nonneg_right hB hD.le).trans (div_le_div_of_nonneg_left (sq_nonneg _) hH hK)

theorem highMidpoint_lower {l h M c cU : ℝ} (hl : 0<l) (hM : M∈Icc l h)
    (hC : c≤cU) : let m := (l+h)/2
    m-cU+(M^2-m^2-(h-l)^2/4)/(2*m)≤M-c := by
  let m := (l+h)/2
  have hm : 0<m := by dsimp [m]; linarith [hM.1,hM.2]
  have he : (M-m)^2≤(h-l)^2/4 := by
    have h₁ : 0≤h-M := sub_nonneg.2 hM.2
    have h₂ : 0≤M-l := sub_nonneg.2 hM.1
    dsimp [m]
    nlinarith only [mul_nonneg h₁ h₂]
  have hf : (M^2-m^2-(h-l)^2/4)/(2*m)≤M-m := by
    apply (div_le_iff₀ (by positivity : 0<2*m)).2
    nlinarith only [he]
  change m-cU+(M^2-m^2-(h-l)^2/4)/(2*m)≤M-c
  linarith only [hf,hC]

/-- Converts the common-warning stationarity condition to the convex
quadratic cut used in the high-posterior certificate, retaining the
actual offset and downward-rounded signed affine rows. -/
theorem highCommonWarning_cut (I : Finset ℕ) (B L e : ℕ→ℝ)
    {H Hp p p1 q1 μ μU M l h : ℝ} (hH : 0<H) (hHp : H≤Hp)
    (hp : 0≤p) (hpL : p≤p1) (hq : 0≤q1)
    (hL : ∀ j,0≤L j) (he : ∀ j,0≤e j)
    (hBl : ∀ j,-e j≤B j) (hBh : ∀ j,B j≤L j)
    (hl : 0<l) (hM : M∈Icc l h) (hc : μ≤μU)
    (hbudget : L 1+(p1*L 2+q1)/2+(∑ j∈I,L j^2/H)≤μ-M) :
    let m := (l+h)/2
    B 1+p*B 2/2+(∑ j∈I,(B j^2-e j^2)/Hp)+
      m-μU+(M^2-m^2-(h-l)^2/4)/(2*m)≤0 := by
  have hmid := highMidpoint_lower hl hM hc
  have hS : (∑ j∈I,(B j^2-e j^2)/Hp)≤∑ j∈I,L j^2/H := by
    exact Finset.sum_le_sum fun j _=>highTrimmed_square (hL j) (he j) hH hHp (hBl j) (hBh j)
  have hB2 := (mul_le_mul_of_nonneg_left (hBh 2) hp).trans (mul_le_mul_of_nonneg_right hpL (hL 2))
  dsimp only at hmid ⊢
  linarith only [hmid,hS,hB2,hbudget,hBh 1,hq]

/-- The exact two-coordinate charge for a certified quadratic remainder.
Off-diagonal entries are paid only once each, hence the factor two. -/
theorem highTwoCoordinate_charge {η J₀₀ J₀₁ J₁₁ x y a b : ℝ}
    (hη : 0≤η) (hx : |x|≤a) (hy : |y|≤b) :
    -η*(J₀₀*x^2+2*J₀₁*x*y+J₁₁*y^2)≤
      η*(max (-J₀₀) 0*a^2+2* |J₀₁| *a*b+max (-J₁₁) 0*b^2) := by
  have ha : 0≤a := (abs_nonneg _).trans hx
  have hb : 0≤b := (abs_nonneg _).trans hy
  have h₀ : -J₀₀*x^2≤max (-J₀₀) 0*a^2 :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg x) hx 2) (le_max_right _ _))
  have h₁ : -J₁₁*y^2≤max (-J₁₁) 0*b^2 :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg y) hy 2) (le_max_right _ _))
  have he : |J₀₁*x*y| ≤|J₀₁| *a*b := by
    rw [abs_mul,abs_mul]
    exact mul_le_mul
      (mul_le_mul_of_nonneg_left hx (abs_nonneg _)) hy (abs_nonneg _) (mul_nonneg (abs_nonneg _) ha)
  have hC := (neg_le_abs (J₀₁*x*y)).trans he
  rw [show -η*(J₀₀*x^2+2*J₀₁*x*y+J₁₁*y^2)=
      η*(-J₀₀*x^2+2*(-(J₀₁*x*y))+-J₁₁*y^2) by ring]
  apply mul_le_mul_of_nonneg_left _ hη
  linarith only [h₀,h₁,hC]

end Response.SATSign
