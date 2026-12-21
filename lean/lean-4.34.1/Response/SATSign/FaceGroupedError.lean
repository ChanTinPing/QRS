module

public import Response.SATSign.FaceGroupedRows
@[expose] public section

namespace Response.SATSign
open Finset

theorem groupedRatio_error {a w A W e d : ℝ}
    (ha : 0≤a) (haw : a≤w) (hw : 0<w) (hW : 0<W)
    (he : |A-a|≤e) (hd : |W-w|≤d) :
    |A/W-a/w|≤(e+d)/W := by
  have h : A/W-a/w=((A-a)-(a/w)*(W-w))/W := by field_simp [hW.ne',hw.ne']; ring
  rw [h,abs_div,abs_of_pos hW]
  apply div_le_div_of_nonneg_right _ hW.le
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_nonneg (div_nonneg ha hw.le)]
  have hB := mul_le_mul ((div_le_one hw).2 haw) hd (abs_nonneg _) (by norm_num)
  linarith only [he,hB]

theorem groupedProduct_error {a w A W e d : ℝ}
    (ha : 0≤a) (hw : 0<w) (hW : 0≤W) (hW' : W≤1) (haw : w*a≤1)
    (he : |A-a|≤e) (hd : |W-w|≤d) :
    |W*A-w*a|≤e+d/w := by
  have h : W*A-w*a=W*(A-a)+(W-w)*a := by ring
  rw [h]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg hW,abs_of_nonneg ha]
  have h1 := mul_le_mul hW' he (abs_nonneg _) (by norm_num)
  have h2 := mul_le_mul hd ((le_div_iff₀ hw).2 (by simpa only [mul_comm] using haw)) ha ((abs_nonneg _).trans hd)
  rw [show d*(1/w)=d/w by ring] at h2
  linarith only [h1,h2]

variable {ι : Type*}

theorem groupedSum_error (s : Finset ι) (x y : ι → ℝ) {ε : ℝ}
    (he : ∀ i∈s,|y i-x i|≤ε) :
    |(∑ i∈s,y i)-(∑ i∈s,x i)|≤(s.card:ℝ)*ε := by
  rw [← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans (by simpa using (sum_le_sum he))

theorem groupedComplement_error (s : Finset ι) (x y : ι → ℝ) {ε z w : ℝ}
    (he : ∀ i∈s,|y i-x i|≤ε) (hw : |z-w|≤ε) :
    |(z-∑ i∈s,y i)-(w-∑ i∈s,x i)|≤((s.card:ℝ)+1)*ε := by
  rw [show (z-∑ i∈s,y i)-(w-∑ i∈s,x i)=(z-w)-((∑ i∈s,y i)-(∑ i∈s,x i)) by ring]
  exact (abs_sub _ _).trans (by linarith only [groupedSum_error s x y he,hw])

theorem groupedRatio_wide384 {a w A W : ℝ}
    (ha : 0≤a) (haw : a≤w) (hw : 0<w) (hW : 7/10^11≤W)
    (he : |A-a|≤100/(2:ℝ)^118) (hd : |W-w|≤1/(2:ℝ)^118) :
    |A/W-a/w|≤1/(2:ℝ)^76 := by
  have hW' : 0<W := (by norm_num : (0:ℝ)<7/10^11).trans_le hW
  apply (groupedRatio_error ha haw hw hW' he hd).trans
  apply (div_le_iff₀ hW').2
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hW (by positivity))
  norm_num

theorem weightedProduct_sum_error (s : Finset ι)
    (x y x' y' w : ι → ℝ)
    {P Q X Y : ℝ}
    (hx : ∀ k∈s,|x' k-x k|≤X) (hy : ∀ k∈s,|y' k-w k*y k|≤Y)
    (hP : ∀ k∈s,|x' k|≤P) (hQ : ∀ k∈s,|y k|≤Q) (hw : ∀ k∈s,0≤w k) :
    |(∑ k∈s,x' k*y' k)-(∑ k∈s,w k*x k*y k)|
      ≤ (s.card:ℝ)*(P*Y)+(∑ k∈s,w k)*(Q*X) := by
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [show (s.card:ℝ)*(P*Y)+(∑ k∈s,w k)*(Q*X)=∑ k∈s,(P*Y+w k*(Q*X)) by
    rw [sum_add_distrib,sum_mul,sum_const,nsmul_eq_mul]]
  apply sum_le_sum
  intro k hk
  have h : x' k*y' k-w k*x k*y k =
      x' k*(y' k-w k*y k)+w k*y k*(x' k-x k) := by ring
  rw [h]
  refine (abs_add_le _ _).trans ?_
  simp only [abs_mul,abs_of_nonneg (hw k hk)]
  have h1 := mul_le_mul (hP k hk) (hy k hk) (abs_nonneg _) ((abs_nonneg _).trans (hP k hk))
  have h2 := mul_le_mul (hQ k hk) (hx k hk) (abs_nonneg _) ((abs_nonneg _).trans (hQ k hk))
  have h3 := mul_le_mul_of_nonneg_left h2 (hw k hk)
  nlinarith only [h1,h3]

/-- Same check for any retained group, or the last group recovered from
the exact full mass. No high row is assumed to have the low partition. -/
theorem groupRatio_partition {s : Finset ι} (x y : ι → ℝ) {w W : ℝ}
    (hW : 7/10^11≤W) (hw : 0<w) (hx : 0≤∑ i∈s,x i)
    (hS : (∑ i∈s,x i)≤w) (hcard : s.card≤99)
    (hd : |W-w|≤1/(2:ℝ)^118) (he : ∀ i∈s, |y i-x i|≤1/(2:ℝ)^118) :
    |(∑ i∈s,y i)/W-(∑ i∈s,x i)/w|≤1/(2:ℝ)^76 ∧
    |(W-∑ i∈s,y i)/W-(w-∑ i∈s,x i)/w|≤1/(2:ℝ)^76 := by
  have hc : (s.card:ℝ)≤99 := by exact_mod_cast hcard
  have hcost : ((s.card:ℝ)+1)*(1/(2:ℝ)^118)≤100/(2:ℝ)^118 := by
    calc
      _ ≤ (100:ℝ)*(1/(2:ℝ)^118) :=
        mul_le_mul_of_nonneg_right (by linarith only [hc]) (by positivity)
      _ = _ := by ring
  have hcost' : (s.card:ℝ)*(1/(2:ℝ)^118)≤100/(2:ℝ)^118 := by
    exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by norm_num : (0:ℝ)≤1)) (by positivity)).trans hcost
  exact ⟨groupedRatio_wide384 hx hS hw hW ((groupedSum_error s x y he).trans hcost') hd,
    groupedRatio_wide384 (sub_nonneg.2 hS) (sub_le_self _ hx) hw hW
      ((groupedComplement_error s x y he hd).trans hcost) hd⟩

theorem groupProduct_partition {s : Finset ι} (x y : ι → ℝ) {w W : ℝ}
    (hW : 0≤W) (hW' : W≤1) (hw : 7/10^11≤w) (hx : 0≤∑ i∈s,x i)
    (hS : w*(∑ i∈s,x i)≤1) (hcard : s.card≤99)
    (hd : |W-w|≤1/(2:ℝ)^118) (he : ∀ i∈s, |y i-x i|≤1/(2:ℝ)^118) :
    |W*(∑ i∈s,y i)-w*(∑ i∈s,x i)|≤1/(2:ℝ)^76 ∧
    |(1-W*(∑ i∈s,y i))-(1-w*(∑ i∈s,x i))|≤1/(2:ℝ)^76 := by
  have hw' : 0<w := (by norm_num : (0:ℝ)<7/10^11).trans_le hw
  have A := groupedProduct_error hx hw' hW hW' hS (groupedSum_error s x y he) hd
  have hc : (s.card:ℝ)≤99 := by exact_mod_cast hcard
  have H : (s.card:ℝ)*(1/(2:ℝ)^118)+(1/(2:ℝ)^118)/w≤1/(2:ℝ)^76 := by
    apply add_le_add (mul_le_mul_of_nonneg_right hc (by positivity))
      (div_le_div_of_nonneg_left (by positivity : (0:ℝ)≤1/(2:ℝ)^118)
        (by norm_num : (0:ℝ)<7/10^11) hw) |>.trans
    norm_num
  exact ⟨A.trans H,by
    rw [show (1-W*(∑ i∈s,y i))-(1-w*(∑ i∈s,x i)) =
      -(W*(∑ i∈s,y i)-w*(∑ i∈s,x i)) by ring,abs_neg]
    exact A.trans H⟩

end Response.SATSign

