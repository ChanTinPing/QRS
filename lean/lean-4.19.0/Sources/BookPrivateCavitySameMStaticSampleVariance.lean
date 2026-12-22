module

public import BookPrivateCavitySameMStaticSampleCovariance
public import BookPrivateCavitySameMStaticFiniteMoments
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open scoped BigOperators
variable {R Ω I : Type*} [Fintype R] [Fintype Ω] [Fintype I] [DecidableEq I]

noncomputable def empiricalRootSq (y : R→ℝ) : ℝ :=
  (∑ i,(y i)^2)/(Fintype.card R:ℝ)

theorem sample_covariance_le_empirical_scale (bad : R→R→Bool) (hSym : ∀ i j,bad i j=bad j i)
    (d : ℕ) (hDeg : ∀ i,(excludedPairRoster bad i).card≤d) (hD : d<Fintype.card R)
    (y : R→ℝ) (hMean : (∑ i,y i)=0) :
    |(∑ i,∑ j∈excludedPairRoster (fun i j=>!bad i j) i,y i*y j)/
      ((Fintype.card R:ℝ)*((Fintype.card R:ℝ)-d))|≤
      ((d:ℝ)/((Fintype.card R:ℝ)-d))*empiricalRootSq y := by
  have hN : 0<(Fintype.card R:ℝ) := by exact_mod_cast (show 0<Fintype.card R by omega)
  have hDd : (d:ℝ)<Fintype.card R := by exact_mod_cast hD
  have hDen : 0<(Fintype.card R:ℝ)*((Fintype.card R:ℝ)-d) := mul_pos hN (sub_pos.mpr hDd)
  rw [abs_div,abs_of_pos hDen,complementaryPair_centered_sum bad y hMean,abs_neg]
  have h := div_le_div_of_nonneg_right (excludedPair_covariance_budget bad hSym d hDeg y) hDen.le
  refine h.trans_eq ?_
  unfold empiricalRootSq
  field_simp [hN.ne',ne_of_gt (sub_pos.mpr hDd)]


omit [Fintype R] in
theorem sample_variance_budget_from_pair_marginals (mass : Ω→ℝ) (sample : Ω→I→R)
    (y : R→ℝ) (B c : ℝ) (hB : 0≤B) (hc : 0≤c) (hI : 0<(Fintype.card I:ℝ))
    (hDiag : ∀ i,finiteWeightedMean mass (fun x=>(y (sample x i))^2)≤B)
    (hCross : ∀ i j,i≠j→finiteWeightedMean mass (fun x=>y (sample x i)*y (sample x j))≤c*B) :
    finiteWeightedMean mass (fun x=>((∑ i,y (sample x i))/(Fintype.card I:ℝ))^2) ≤
      (1/(Fintype.card I:ℝ)+c)*B := by
  let n := (Fintype.card I:ℝ)
  have hScale : finiteWeightedMean mass (fun x=>((∑ i,y (sample x i))/n)^2)=
      (finiteWeightedMean mass (fun x=>(∑ i,y (sample x i))^2))/n^2 := by
    unfold finiteWeightedMean
    simp_rw [div_pow,←mul_div_assoc]
    rw [←Finset.sum_div]
  rw [hScale,finiteWeightedMean_count_sq mass Finset.univ (fun i x=>y (sample x i))]
  apply (div_le_iff₀ (sq_pos_of_pos hI)).mpr
  have hRows (i : I) :
      (∑ j,finiteWeightedMean mass (fun x=>y (sample x i)*y (sample x j)))≤B+n*(c*B) := by
    rw [←Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    have hg : (∑ j∈Finset.univ.erase i,
      finiteWeightedMean mass (fun x=>y (sample x i)*y (sample x j)))≤n*(c*B) := by
      calc
        _ ≤ ∑ _j∈Finset.univ.erase i,c*B :=
          Finset.sum_le_sum (fun j hj=>hCross i j (Finset.ne_of_mem_erase hj).symm)
        _ ≤ _ := by
          simp only [Finset.sum_const,nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by
            have hh := Finset.card_le_card (Finset.erase_subset i (Finset.univ : Finset I))
            rw [Finset.card_univ] at hh
            dsimp [n]
            exact_mod_cast hh) (mul_nonneg hc hB)
    have hd := hDiag i
    simp_rw [pow_two] at hd
    linarith
  calc
    _ ≤ ∑ _i : I,(B+n*(c*B)) := Finset.sum_le_sum fun i _=>hRows i
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      change n*(B+n*(c*B))=(1/n+c)*B*n^2
      have hn : n ≠ 0 := hI.ne'
      rw [one_div,add_mul,add_mul,show n⁻¹*B*n^2 = B*(n⁻¹*n)*n by ring, inv_mul_cancel₀ hn]
      ring

end JSP960.BookPrivateCavity.SameM
