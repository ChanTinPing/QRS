module

public import Response.SATSign.FaceRawNormalize
@[expose] public section

namespace Response.SATSign
open Finset
variable {ι : Type*}

theorem floorBlocks_error (s : Finset ι) (a d : ι → ℤ)
    (hd : ∀ i∈s,0<d i) :
    |((∑ i∈s,a i/d i):ℤ)- (∑ i∈s,(a i:ℝ)/(d i:ℝ))|≤(s.card:ℝ) := by
  push_cast
  apply abs_le.2
  have hLo := sum_le_sum fun i hi=>(div_sub_one_lt_floor (a i) (hd i hi)).le
  have hHi := sum_le_sum fun i hi=>floor_le_div (a i) (hd i hi)
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one] at hLo
  constructor
  · linarith only [hLo]
  · have hcard : 0≤(s.card:ℝ) := by positivity
    linarith only [hHi,hcard]

theorem matrixRaw_budget :
    2*((52/10:ℝ)/2^37+(142/100:ℝ)*3844/2^47+32/2^42+1/10^13) < 2/10^10 := by
  norm_num

theorem matrixGroup_budget :
    (1:ℝ)/2^37+3844/2^47+32/2^42+3/10^12 < 5/10^11 := by
  norm_num

/-- Raw pre-quantization errors carry the same arm-pair weights as the
signal; only quantizing each weighted Q pays the number of arm pairs. -/
theorem weightedProduct_precise (s : Finset ι)
    (x y x' y' w : ι → ℝ) {P Q E₁ E₂ θ₁ θ₂ : ℝ}
    (hX : ∀ i∈s,|x' i-x i|≤E₁+θ₁)
    (hY : ∀ i∈s,|y' i-w i*y i|≤E₂+w i*θ₂)
    (hP : ∀ i∈s,|x' i|≤P) (hQ : ∀ i∈s,|y i|≤Q)
    (hw : ∀ i∈s,0≤w i) (hM : ∑ i∈s,w i=1) :
    |(∑ i∈s,x' i*y' i)-(∑ i∈s,w i*x i*y i)| ≤
      (s.card:ℝ)*(P*E₂)+Q*E₁+(Q*θ₁+P*θ₂) := by
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have H (i : ι) (hi : i∈s) :
      |x' i*y' i-w i*x i*y i|≤P*E₂+w i*(Q*E₁+(Q*θ₁+P*θ₂)) := by
    rw [show x' i*y' i-w i*x i*y i =
      x' i*(y' i-w i*y i)+w i*y i*(x' i-x i) by ring]
    refine (abs_add_le _ _).trans ?_
    simp only [abs_mul,abs_of_nonneg (hw i hi)]
    have h1 := mul_le_mul (hP i hi) (hY i hi) (abs_nonneg _) ((abs_nonneg _).trans (hP i hi))
    have h2 := mul_le_mul (hQ i hi) (hX i hi) (abs_nonneg _) ((abs_nonneg _).trans (hQ i hi))
    have h3 := mul_le_mul_of_nonneg_left h2 (hw i hi)
    nlinarith only [h1,h3]
  refine (sum_le_sum H).trans (le_of_eq ?_)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← sum_mul,hM,one_mul]
  ring

theorem matrixEntry_wide_raw (s : Finset ι) (w x y x' y' : ι → ℝ)
    (hcard : s.card≤3844) (hw : ∀ i∈s,0≤w i) (hM : ∑ i∈s,w i=1)
    (hX : ∀ i∈s,|x' i-x i|≤1/2^37+1/2^118)
    (hY : ∀ i∈s,|y' i-w i*y i|≤1/2^47+w i/2^118)
    (hP : ∀ i∈s,|x' i|≤142/100) (hQ : ∀ i∈s,|y i|≤52/10)
    {r : ℝ} (hRound : |r-∑ i∈s,x' i*y' i|≤32/2^42) :
    |r-∑ i∈s,w i*x i*y i|≤1/10^10 := by
  have H := weightedProduct_precise s x y x' y' w hX
    (fun i hi=>by
      rw [show w i*(1/(2:ℝ)^118)=w i/(2:ℝ)^118 by ring]
      exact hY i hi) hP hQ hw hM
  have hcr : (s.card:ℝ)≤3844 := by exact_mod_cast hcard
  rw [show r-∑ i∈s,w i*x i*y i=(r-∑ i∈s,x' i*y' i)+
    ((∑ i∈s,x' i*y' i)-(∑ i∈s,w i*x i*y i)) by ring]
  refine (abs_add_le _ _).trans ((add_le_add hRound H).trans ?_)
  have hN := mul_le_mul_of_nonneg_right hcr
    (by norm_num : (0:ℝ)≤142/100*(1/2^47))
  norm_num at hN ⊢
  linarith only [hN]

theorem matrixEntry_wide_group (s : Finset ι) (w x y x' y' : ι → ℝ)
    (hcard : s.card≤3844) (hw : ∀ i∈s,0≤w i) (hM : ∑ i∈s,w i=1)
    (hX : ∀ i∈s,|x' i-x i|≤1/2^37+1/2^76)
    (hY : ∀ i∈s,|y' i-w i*y i|≤1/2^47+w i/2^76)
    (hP : ∀ i∈s,|x' i|≤100000000001/10^11) (hQ : ∀ i∈s,|y i|≤1)
    {r : ℝ} (hRound : |r-∑ i∈s,x' i*y' i|≤32/2^42) :
    |r-∑ i∈s,w i*x i*y i|≤5/10^11 := by
  have H := weightedProduct_precise s x y x' y' w hX
    (fun i hi=>by
      rw [show w i*(1/(2:ℝ)^76)=w i/(2:ℝ)^76 by ring]
      exact hY i hi) hP hQ hw hM
  have hcr : (s.card:ℝ)≤3844 := by exact_mod_cast hcard
  rw [show r-∑ i∈s,w i*x i*y i=(r-∑ i∈s,x' i*y' i)+
    ((∑ i∈s,x' i*y' i)-(∑ i∈s,w i*x i*y i)) by ring]
  refine (abs_add_le _ _).trans ((add_le_add hRound H).trans ?_)
  have hN := mul_le_mul_of_nonneg_right hcr
    (by norm_num : (0:ℝ)≤100000000001/10^11*(1/2^47))
  norm_num at hN ⊢
  linarith only [hN]

def signedLimbLo (a : ℤ) (d : ℕ) : ℤ :=
  if a<0 then -(a.natAbs%d:ℕ) else (a.natAbs%d:ℕ)

def signedLimbHi (a : ℤ) (d : ℕ) : ℤ :=
  if a<0 then -(a.natAbs/d:ℕ) else (a.natAbs/d:ℕ)

theorem signedLimb_decompose (a : ℤ) (d : ℕ) :
    signedLimbLo a d+(d:ℤ)*signedLimbHi a d=a := by
  have h : ((a.natAbs%d:ℕ):ℤ)+(d:ℤ)*((a.natAbs/d:ℕ):ℤ)=(a.natAbs:ℤ) := by
    exact_mod_cast Nat.mod_add_div a.natAbs d
  unfold signedLimbLo signedLimbHi
  split_ifs with ha
  · calc
      _ = -(((a.natAbs%d:ℕ):ℤ)+(d:ℤ)*((a.natAbs/d:ℕ):ℤ)) := by ring
      _ = -(a.natAbs:ℤ) := congrArg Neg.neg h
      _ = a := (Int.eq_neg_natAbs_of_nonpos ha.le).symm
  · rw [Int.natAbs_of_nonneg (le_of_not_gt ha)] at h
    exact h

theorem signedLimb_product (a b : ℤ) (d e : ℕ) :
    a*b=signedLimbLo a d*signedLimbLo b e+
        (d:ℤ)*(signedLimbHi a d*signedLimbLo b e)+
        (e:ℤ)*(signedLimbLo a d*signedLimbHi b e)+
        (d:ℤ)*(e:ℤ)*(signedLimbHi a d*signedLimbHi b e) := by
  nth_rw 1 [← signedLimb_decompose a d,← signedLimb_decompose b e]
  ring

variable [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- The 0.00006 backup payment in the raw basis of the release proof.
Individual raw-entry accuracy is the explicit hypothesis. -/
theorem rawNormalize_small (r : ι → ι → ℤ) (K : ι → ι → ℝ) (W : ι → ℤ)
    (hN : Fintype.card ι≤2496)
    (hW0 : ∀ i,2≤W i) (hW1 : ∀ i,W i≤9312)
    (hK : ∀ i j,|(r i j:ℝ)/(2:ℝ)^42-K i j|≤2/10^10)
    (x : ι → ℝ) :
    |bilinearRows (rawNormalize r K W ((2:ℤ)^41)) x x|
      ≤ (6/10^5:ℝ)*∑ i,(x i)^2 := by
  let Z := (2:ℤ)^41
  let e : ℝ := 2/10^10
  have hr : (Z:ℝ)=(2:ℝ)^41 := by unfold Z; push_cast; norm_num
  have hZ : 0<Z := by unfold Z; positivity
  have hK' (i j : ι) : |(r i j:ℝ)/(2*Z)-K i j|≤e := by
    rw [hr,show (2:ℝ)*2^41=2^42 by norm_num]
    exact hK i j
  have H := finiteEntrywise_bound (rawNormalize r K W Z) x
    (show 0≤69*e+18624/(Z:ℝ) by positivity)
    (rawNormalize_entry r K W hZ (show 0≤e by positivity) hW0 hW1 hK')
  refine H.trans (mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _=>sq_nonneg _))
  rw [hr]
  have hNr : (Fintype.card ι:ℝ)≤2496 := by exact_mod_cast hN
  exact (mul_le_mul_of_nonneg_right hNr (by positivity)).trans (by unfold e; norm_num)

end Response.SATSign
