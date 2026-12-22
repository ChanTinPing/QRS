module

public import SATDotNorthObjective
@[expose] public section

/-! Outward replacement of true prior moments and matrix coefficients in
the North surrogate. Discarding the sign of a coordinate would invalidate
the matrix comparison; the actual squared defects are nonnegative. -/
noncomputable section
namespace Response.SATSign.Middle.NorthFinite
open Set Finset Real

private theorem root_gap_factor {n y : ℝ} (hn : 0<n) (hy : 0≤y) :
    0<√(n^2+y)+n ∧
    y/(√(n^2+y)+n)=√(n^2+y)-n := by
  have hroot : √(n^2+y)^2=n^2+y := sq_sqrt (by positivity)
  have hd : 0<√(n^2+y)+n := add_pos_of_nonneg_of_pos (sqrt_nonneg _) hn
  refine ⟨hd,(div_eq_iff hd.ne').mpr ?_⟩
  nlinarith only [hroot]

private theorem root_balance {n y : ℝ} (hn : 0<n) (hy : 0≤y) :
    n/(√(n^2+y)+n)=(1-y/(√(n^2+y)+n)^2)/2 := by
  let s := √(n^2+y)+n
  obtain ⟨hp,hGap⟩ := root_gap_factor hn hy
  change 0<s at hp
  change y/s=√(n^2+y)-n at hGap
  have he : y=(s-2*n)*s := by
    rw [show s-2*n=√(n^2+y)-n by unfold s; ring]
    exact (div_eq_iff hp.ne').mp hGap
  change n/s=(1-y/s^2)/2
  rw [he]
  field_simp [hp.ne']
  ring

private theorem loss_div_shape {r n y : ℝ} (hn : 0<n) (hy : 0≤y) :
    yLoss r n y = (y^2/(√(n^2+y)+n))*((r-1/3)-n/(√(n^2+y)+n)/3) := by
  let m := √(n^2+y)
  let s := m+n
  obtain ⟨hp,hGap⟩ := root_gap_factor hn hy
  change 0<s at hp
  change y/s=m-n at hGap
  have he : y=(m-n)*s := (div_eq_iff hp.ne').mp hGap
  change loss r m n=y^2/s*(r-1/3-n/s/3)
  rw [he]
  unfold loss
  field_simp [hp.ne']
  unfold s
  ring

/-- At fixed squared defect, an outward upper prior bound can only
decrease the positive loss. This is the direction used by the certificate. -/
theorem yLoss_prior_antitone {r n N y : ℝ} (hr : 1/2≤r)
    (hn : 0<n) (hN : n≤N) (hy : 0≤y) :
    yLoss r N y≤yLoss r n y := by
  let s := √(n^2+y)+n
  let S := √(N^2+y)+N
  have hN' := hn.trans_le hN
  have hs : 0<s := (root_gap_factor hn hy).1
  have hS : 0<S := (root_gap_factor hN' hy).1
  have hsS : s≤S :=
    add_le_add (sqrt_le_sqrt (add_le_add (pow_le_pow_left₀ hn.le hN 2) le_rfl)) hN
  have hRatio : n/s≤N/S := by
    have hh := div_le_div_of_nonneg_left hy (pow_pos hs 2) (pow_le_pow_left₀ hs.le hsS 2)
    change n/(√(n^2+y)+n)≤N/(√(N^2+y)+N)
    rw [root_balance hn hy,root_balance hN' hy]
    change (1-y/s^2)/2 ≤ (1-y/S^2)/2
    linarith only [hh]
  have hSize : N/S≤1/2 := by
    have hc := root_balance hN' hy
    change N/S=(1-y/S^2)/2 at hc
    linarith only [hc,div_nonneg hy (sq_nonneg S)]
  have hF : 0≤r-1/3-N/S/3 := by linarith only [hSize,hr]
  rw [loss_div_shape hN' hy,loss_div_shape hn hy]
  change (y^2/S)*(r-1/3-N/S/3)≤(y^2/s)*(r-1/3-n/s/3)
  exact mul_le_mul (div_le_div_of_nonneg_left (sq_nonneg y) hs hsS)
    (by linarith only [hRatio]) hF (by positivity)

variable {I : Type} [Fintype I]

theorem coefficient_majorant (A B : I→I→ℝ) (x : I→ℝ)
    (hAB : ∀ i j,A i j≤B i j) (hx : ∀ i,0≤x i) :
    form A x≤form B x := by
  unfold form
  exact sum_le_sum fun i _=>sum_le_sum fun j _=>
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hAB i j) (hx i)) (hx j)

theorem score_outward (A B : I→I→ℝ) (p w n N x : I→ℝ) (r c C : ℝ)
    (hAB : ∀ i j,A i j≤B i j) (hr : 1/2≤r) (hc : c≤C)
    (hn : ∀ i,0<n i) (hN : ∀ i,n i≤N i) (hw : ∀ i,0≤w i) (hx : ∀ i,0≤x i) :
    score A p w n r c x≤score B p w N r C x := by
  have hA := coefficient_majorant A B x hAB hx
  have hL : (∑ i,w i*yLoss r (N i) (x i))≤∑ i,w i*yLoss r (n i) (x i) :=
    sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (yLoss_prior_antitone hr (hn i) (hN i) (hx i)) (hw i)
  unfold score
  linarith only [hA,hL,hc]

theorem score_pay_gram (A : I→I→ℝ) (β w n x : I→ℝ) (r c θ B : ℝ)
    (hθ : 0≤θ) (hB : (∑ i,β i*x i)≤B) :
    score A (fun _=>0) w n r c x ≤ score A (fun i=>θ*β i) w n r (c+θ*B) x := by
  unfold score
  simp only [zero_mul,sum_const_zero,mul_assoc,← mul_sum]
  linarith only [mul_le_mul_of_nonneg_left hB hθ]

#print axioms yLoss_prior_antitone
#print axioms score_outward
#print axioms score_pay_gram
end Response.SATSign.Middle.NorthFinite
