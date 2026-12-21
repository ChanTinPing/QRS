module

public import TrueFourCycleIndependentOffNativeTrueLongRootForkRelativeFinitePower
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Matrix
open scoped Classical BigOperators
noncomputable section

theorem off_long_root_flat_entry_exact
    {I : Type*} [Fintype I] (B C : Matrix I I ℝ) (d : ℝ) (i j : I) :
    (B*Matrix.of (fun _ _ : I=>d⁻¹)*C) i j=
      ((∑ u,B i u)*d⁻¹)*(∑ v,C v j) := by
  rw [Matrix.mul_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  rw [Matrix.mul_apply]
  simp only [Matrix.of_apply]
  rw [←Finset.sum_mul]

/-- Sharp first-return estimate needs the row defect of the signed E,
not just a polynomial mixing upper envelope for the unsigned link. -/
theorem off_long_root_first_mixed_entry
    {I : Type*} [Fintype I] [DecidableEq I] (P E : Matrix I I ℝ)
    (d δ B C err : ℝ) (hd : 0<d) (hB : 0≤B) (hδ : 0≤δ) (hC : 0≤C)
    (hK : ℕ) (hKpos : 0<hK) (i j : I)
    (hFlat : P-E=Matrix.of (fun _ _ : I=>d⁻¹))
    (hBase : |(∑ v,(P^(hK-1)) i v)-1|≤C*δ)
    (hRow : ∀ k<hK, |∑ v,(P^k) i v|≤B)
    (hCol : ∀ k<hK,0<k→|∑ v,(E^k) v j|≤C*δ)
    (hSpec : |(E^hK) i j|≤err) :
    |d*(P^hK) i j-1| ≤ d*err+C*δ+(hK:ℝ)*(B*(C*δ)) := by
  let T (k : ℕ) := d*((P^(hK-1-k))*(P-E)*E^k) i j
  have hT0 : T 0=(∑ v,(P^(hK-1)) i v) := by
    unfold T
    rw [hFlat,pow_zero,mul_one,Nat.sub_zero,Matrix.mul_apply]
    simp only [Matrix.of_apply]
    rw [←Finset.sum_mul]
    field_simp [hd.ne']
  have hTk (k : ℕ) (hk : k<hK) (hk0 : 0<k) : |T k|≤B*(C*δ) := by
    unfold T
    rw [hFlat,off_long_root_flat_entry_exact]
    have h : d*(((∑ u,(P^(hK-1-k)) i u)*d⁻¹)*(∑ v,(E^k) v j)) =
        (∑ u,(P^(hK-1-k)) i u)*(∑ v,(E^k) v j) := by field_simp [hd.ne']
    rw [h,abs_mul]
    exact mul_le_mul (hRow _ (by omega)) (hCol k hk hk0) (abs_nonneg _) hB
  have hRe : d*(P^hK) i j-1 =
      d*(E^hK) i j + (T 0-1) + ∑ k∈(range hK).erase 0,T k := by
    have hTel := congrArg (fun M : Matrix I I ℝ=>M i j) (off_long_root_relative_power_tele P E hK)
    simp only [Matrix.sub_apply,Matrix.sum_apply] at hTel
    have hSum : ∑ k∈range hK,T k = (d*(P^hK) i j-d*(E^hK) i j) := by
      rw [←Finset.mul_sum,←hTel]
      ring
    have hSplit := Finset.sum_erase_add (s:=range hK) T (mem_range.mpr hKpos)
    linarith only [hSum,hSplit]
  rw [hRe]
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · rw [abs_mul,abs_of_nonneg hd.le]
    exact mul_le_mul_of_nonneg_left hSpec hd.le
  · simpa only [hT0] using hBase
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ k ∈ (range hK).erase 0,B*(C*δ) := by
        apply Finset.sum_le_sum
        intro k hk
        exact hTk k (mem_range.mp (mem_erase.mp hk).2) (Nat.pos_of_ne_zero (mem_erase.mp hk).1)
      _ ≤ _ := by
        rw [Finset.sum_const,nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right _ (mul_nonneg hB (mul_nonneg hC hδ))
        exact_mod_cast ((Finset.card_erase_le).trans_eq (Finset.card_range hK))

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
