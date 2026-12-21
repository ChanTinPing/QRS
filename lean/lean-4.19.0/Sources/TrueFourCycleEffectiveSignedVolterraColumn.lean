module

public import TrueFourCycleEffectiveSignedVolterraScalar
public import TrueFourCycleEffectiveSignedPrefixTwoArmTransposed
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix MeasureTheory Finset Set intervalIntegral
open scoped Classical BigOperators Interval
noncomputable section
variable {I : Type*} [Fintype I]

theorem effective_signed_column_mul_pointwise (A B : Matrix I I ℝ) {p : ℝ}
    (hA : ∀ j,columnAbs A j≤p) (j : I) :
    columnAbs (A*B) j≤p*columnAbs B j := by
  unfold columnAbs at *
  calc
    _ ≤ ∑ i,∑ k,|A i k| * |B k j| :=
      Finset.sum_le_sum (fun i _=>effective_matrix_mul_abs_le_sum A B i j)
    _ = ∑ k,(∑ i,|A i k|)*|B k j| := by rw [Finset.sum_comm]; simp only [Finset.sum_mul]
    _ ≤ ∑ k,p*|B k j| := Finset.sum_le_sum (fun k _=>mul_le_mul_of_nonneg_right (hA k) (abs_nonneg _))
    _ = _ := (Finset.mul_sum _ _ _).symm

theorem effective_signed_entry_product_continuous (F G : ℝ→Matrix I I ℝ)
    (hF : ∀ i j,Continuous (fun t=>F t i j)) (hG : ∀ i j,Continuous (fun t=>G t i j)) :
    ∀ i j,Continuous (fun t=>(F t*G t) i j) := by
  intro i j
  simp only [Matrix.mul_apply]
  exact continuous_finset_sum _ (fun k _=>(hF i k).mul (hG k j))

set_option maxHeartbeats 2300000 in
theorem effective_nonauto_signed_column (F R U : ℝ→Matrix I I ℝ) {a b P δ : ℝ}
    (hab : a≤b) (hP : 0≤P) (hδ : 0≤δ)
    (hF : ∀ i j,Continuous (fun t=>F t i j))
    (hR : ∀ i j,Continuous (fun t=>R t i j))
    (hU : ∀ i j,Continuous (fun t=>U t i j))
    (hBase : ∀ t∈Set.Icc 0 (b-a),∀ j,columnAbs (F t) j≤P)
    (hPert : ∀ t∈Set.Icc a b,∀ j,columnAbs (R t) j≤δ)
    (hDuh : ∀ t∈Set.Icc a b,∀ i j,
      U t i j=F (t-a) i j-(∫ s in a..t,(F (t-s)*R s*U s) i j)) :
    ∀ t∈Set.Icc a b,∀ j,columnAbs (U t) j≤P*Real.exp ((P*δ)*(t-a)) := by
  intro t ht j
  let g := fun s=>columnAbs (U s) j
  have hg : Continuous g := by
    unfold g columnAbs
    exact continuous_finset_sum _ (fun i _=>(hU i j).abs)
  apply effective_signed_volterra_scalar g hg hab (mul_nonneg hP hδ) _ t ht
  intro v hv
  let H := fun s=>F (v-s)*R s*U s
  have hH (i : I) : Continuous (fun s=>H s i j) :=
    effective_signed_entry_product_continuous (fun s=>F (v-s)*R s) U
      (effective_signed_entry_product_continuous (fun s=>F (v-s)) R
        (fun x y=>(hF x y).comp (continuous_const.sub continuous_id)) hR) hU i j
  have hJ (s : ℝ) (hs : s∈Set.Icc a v) : columnAbs (H s) j≤(P*δ)*g s := by
    have hV : v-s∈Set.Icc 0 (b-a) := ⟨sub_nonneg.mpr hs.2,by linarith only [hv.2,hs.1]⟩
    exact effective_signed_column_mul_pointwise (F (v-s)*R s) (U s)
      (effective_column_budget_matrix_mul _ _ hP (hBase _ hV)
        (hPert s ⟨hs.1,hs.2.trans hv.2⟩)) j
  change columnAbs (U v) j≤_
  unfold columnAbs at ⊢
  calc
    _ ≤ ∑ i,(|F (v-a) i j|+∫ s in a..v,|H s i j|) := by
      refine Finset.sum_le_sum (fun i _=>?_ )
      rw [hDuh v hv i j]
      exact (abs_sub _ _).trans (add_le_add_left (intervalIntegral.abs_integral_le_integral_abs hv.1) _)
    _ = columnAbs (F (v-a)) j+(∫ s in a..v,columnAbs (H s) j) := by
      unfold columnAbs
      rw [Finset.sum_add_distrib,intervalIntegral.integral_finset_sum
        (fun i _=>(hH i).abs.intervalIntegrable _ _)]
    _ ≤ P+(∫ s in a..v,(P*δ)*g s) := add_le_add
      (hBase (v-a) ⟨sub_nonneg.mpr hv.1,sub_le_sub_right hv.2 _⟩ j)
      (intervalIntegral.integral_mono_on hv.1
        ((continuous_finset_sum _ (fun i _=>(hH i).abs)).intervalIntegrable _ _)
        ((continuous_const.mul hg).intervalIntegrable _ _) hJ)
    _ = _ := by rw [intervalIntegral.integral_const_mul]

#print axioms effective_nonauto_signed_column
end
end JSP960.TrueFourCycle
