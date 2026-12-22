module

public import SATDotNorthIntegerStep
@[expose] public section

/-! Final outward radii and objective comparisons. Per-row sums are
checked after rounding upward, which is the original replay's final
rational computation. -/
noncomputable section
namespace Response.SATSign.Middle.NorthFinite
open Set Finset Real

theorem yLoss_center_lower {r n c l : ℝ} (hr : 1/2≤r) (hn : 0≤n)
    (hl : n≤l) (hm : l≤√(n^2+c)) :
    loss r l n≤yLoss r n c := by
  have h₀ : 0≤r-1/3 := by linarith only [hr]
  have h₁ : 0≤(r-1/3)*l+(r-2/3)*n := by
    linarith only [mul_nonneg h₀ (sub_nonneg.mpr hl),mul_nonneg (show 0≤2*r-1 by linarith only [hr]) hn]
  unfold loss yLoss loss
  exact mul_le_mul (add_le_add (mul_le_mul_of_nonneg_left hm h₀) le_rfl)
    (pow_le_pow_left₀ (sub_nonneg.mpr hl) (sub_le_sub_right hm _) 2)
    (sq_nonneg _) (h₁.trans (add_le_add (mul_le_mul_of_nonneg_left hm h₀) le_rfl))

theorem curvature_outward {r n D l u L U m M : ℝ}
    (hA : 1/3≤r) (hB : r≤1) (hD : 0≤D)
    (hm : 0≤m) (hL : 0<L) (hl : l≤m) (hu : m≤u) (hML : L≤M) (hMU : M≤U)
    (h : D*(u+U)^2≤(r-1/3)*(l+L/2)-(1-r)*n^2/(2*L)) :
    D*(m+M)^2≤(r-1/3)*(m+M/2)-(1-r)*n^2/(2*M) := by
  have hM : 0<M := hL.trans_le hML
  have hp := pow_le_pow_left₀ (add_nonneg hm hM.le) (add_le_add hu hMU) 2
  have ha := mul_le_mul_of_nonneg_left
    (add_le_add hl (div_le_div_of_nonneg_right hML (by norm_num : (0:ℝ)≤2)))
    (sub_nonneg.mpr hA)
  have hb := div_le_div_of_nonneg_left (mul_nonneg (sub_nonneg.mpr hB) (sq_nonneg n))
    (by positivity : 0<2*L) (mul_le_mul_of_nonneg_left hML (by norm_num : (0:ℝ)≤2))
  linarith only [mul_le_mul_of_nonneg_left hp hD,h,ha,hb]

theorem grad_loss_radius {r w n c l u p d : ℝ}
    (hr : 1/2<r) (hr' : r≤1) (hn : 0<n) (hw : 0≤w) (hd : 0≤d)
    (hl : n≤l) (h₀ : l≤√(n^2+c)) (h₁ : √(n^2+c)≤u) :
    |p-w*lossSlope r (√(n^2+c)) n| *d≤
      max (|p-w*lossSlope r l n|) (|p-w*lossSlope r u n|)*d := by
  have hM := (lossSlope_strictOn hr hr' hn).monotoneOn
  have hA := mul_le_mul_of_nonneg_left (hM hl (hl.trans h₀) h₀) hw
  have hB := mul_le_mul_of_nonneg_left (hM (hl.trans h₀) (hl.trans (h₀.trans h₁)) h₁) hw
  apply mul_le_mul_of_nonneg_right _ hd
  rw [abs_le]
  constructor
  · calc
      _ ≤ -|p-w*lossSlope r u n| := neg_le_neg (le_max_right _ _)
      _ ≤ p-w*lossSlope r u n := neg_abs_le _
      _ ≤ _ := by linarith only [hB]
  · calc
      _ ≤ p-w*lossSlope r l n := by linarith only [hA]
      _ ≤ |p-w*lossSlope r l n| := le_abs_self _
      _ ≤ _ := le_max_left _ _

variable {I : Type} [Fintype I]

theorem final_witness_upper
    (A : I→I→ℝ) (p w n : I→ℝ) (r K b : ℝ) (hA : ∀ i j,A i j=A j i)
    (B : Window I) (c rad D part rest : I→ℝ)
    (hw : ∀ i,0≤w i) (hrad : ∀ i,0≤rad i)
    (hx : ∀ x∈B.set, ∀ i,|x i-c i|≤rad i)
    (hLoss : ∀ x∈B.set, ∀ i, yLoss r (n i) (c i)+
      lossSlope r (√((n i)^2+c i)) (n i)*(x i-c i)+D i*(x i-c i)^2≤yLoss r (n i) (x i))
    (hPart : ∀ i,
      c i*(∑ j,A i j*c j)-p i*c i-w i*yLoss r (n i) (c i)+
      |grad A p c i - w i*lossSlope r (√((n i)^2+c i)) (n i)| * rad i≤part i)
    (hRest : ∀ i, rad i*max 0 ((∑ j,|A i j| * rad j)-w i*D i*rad i)≤rest i)
    (hAdd : K+(∑ i,part i)+(∑ i,rest i)≤b) :
    ∀ x∈B.set,score A p w n r K x≤b := by
  intro x hx'
  have h := score_radius_upper A p w n r K hA c x rad D hw hrad (hx x hx') (hLoss x hx')
  have hP := sum_le_sum (s:=univ) fun i _=>hPart i
  have hR := sum_le_sum (s:=univ) fun i _=>hRest i
  have he : (∑ i,c i*(∑ j,A i j*c j))=form A c := by
    unfold form
    simp only [mul_sum]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    ring
  simp only [sum_add_distrib,sum_sub_distrib,he] at hP
  unfold score at h ⊢
  linarith only [h,hP,hR,hAdd]

#print axioms yLoss_center_lower
#print axioms curvature_outward
#print axioms grad_loss_radius
#print axioms final_witness_upper
end Response.SATSign.Middle.NorthFinite
