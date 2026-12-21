module

public import TrueFourCycleEffectiveSignedVolterraColumn
public import Mathlib.Topology.Order.Lattice
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix MeasureTheory Finset Set intervalIntegral
open scoped Classical BigOperators Interval
noncomputable section
variable {I : Type*} [Fintype I]

theorem effective_signed_row_integral_le (H : ℝ→Matrix I I ℝ) (f : ℝ→ℝ)
    (hH : ∀ i j,Continuous (fun t=>H t i j)) (hf : Continuous f)
    {a b : ℝ} (hab : a≤b) (i : I) (h : ∀ t∈Set.Icc a b,rowAbs (H t) i≤f t) :
    (∑ j,|∫ t in a..b,H t i j|)≤∫ t in a..b,f t := by
  calc
    _ ≤ ∑ j,∫ t in a..b,|H t i j| := Finset.sum_le_sum
      (fun j _=>intervalIntegral.abs_integral_le_integral_abs hab)
    _ = ∫ t in a..b,rowAbs (H t) i := by
      unfold rowAbs
      rw [intervalIntegral.integral_finset_sum (fun j _=>(hH i j).abs.intervalIntegrable _ _)]
    _ ≤ _ := intervalIntegral.integral_mono_on hab
      ((continuous_finset_sum _ (fun j _=>(hH i j).abs)).intervalIntegrable _ _)
      (hf.intervalIntegrable _ _) h

set_option maxHeartbeats 1900000 in
theorem effective_nonauto_signed_left_row (F R U : ℝ→Matrix I I ℝ) {a b P δ : ℝ}
    (hab : a≤b) (hP : 0≤P) (hδ : 0≤δ)
    (hF : ∀ i j,Continuous (fun t=>F t i j))
    (hR : ∀ i j,Continuous (fun t=>R t i j))
    (hU : ∀ i j,Continuous (fun t=>U t i j))
    (hBase : ∀ t∈Set.Icc 0 (b-a),∀ i,rowAbs (F t) i≤P)
    (hPert : ∀ t∈Set.Icc a b,∀ i,rowAbs (R t) i≤δ)
    (hDuh : ∀ t∈Set.Icc a b,∀ i j,
      U t i j=F (t-a) i j-(∫ s in a..t,(F (t-s)*R s*U s) i j)) :
    ∀ t∈Set.Icc a b,∀ i,rowAbs (U t) i≤P*Real.exp ((P*δ)*(t-a)) := by
  intro t ht i
  have hne : (Finset.univ : Finset I).Nonempty := ⟨i,Finset.mem_univ i⟩
  let g := fun s=>Finset.univ.sup' hne (fun j=>rowAbs (U s) j)
  have hg : Continuous g := by
    apply Continuous.finset_sup'_apply hne
    intro j _
    unfold rowAbs
    exact continuous_finset_sum _ (fun k _=>(hU j k).abs)
  have hSup (s : ℝ) (j : I) : rowAbs (U s) j≤g s := Finset.le_sup' _ (Finset.mem_univ _)
  have hg0 (s : ℝ) : 0≤g s := (Finset.sum_nonneg (fun _ _=>abs_nonneg _)).trans (hSup s i)
  refine (hSup t i).trans (effective_signed_volterra_scalar g hg hab (mul_nonneg hP hδ) ?_ t ht)
  intro v hv
  apply Finset.sup'_le
  intro x _
  let K := fun s=>F (v-s)*R s*U s
  have hK : ∀ i j,Continuous (fun s=>K s i j) :=
    effective_signed_entry_product_continuous (fun s=>F (v-s)*R s) U
      (effective_signed_entry_product_continuous (fun s=>F (v-s)) R
        (fun x y=>(hF x y).comp (continuous_const.sub continuous_id)) hR) hU
  have hKM (s : ℝ) (hs : s∈Set.Icc a v) : rowAbs (K s) x≤(P*δ)*g s := by
    exact effective_row_budget_matrix_mul (F (v-s)*R s) (U s) (hg0 s)
      (effective_row_budget_matrix_mul _ _ hδ
        (hBase _ ⟨sub_nonneg.mpr hs.2,by linarith only [hv.2,hs.1]⟩)
        (hPert _ ⟨hs.1,hs.2.trans hv.2⟩)) (hSup s) x
  unfold rowAbs
  calc
    _ ≤ ∑ j,(|F (v-a) x j|+|∫ s in a..v,K s x j|) := by
      apply Finset.sum_le_sum
      intro j _
      rw [hDuh v hv x j]
      exact abs_sub _ _
    _ = rowAbs (F (v-a)) x+(∑ j,|∫ s in a..v,K s x j|) := by rw [rowAbs,Finset.sum_add_distrib]
    _ ≤ P+(∫ s in a..v,(P*δ)*g s) := add_le_add
      (hBase (v-a) ⟨sub_nonneg.mpr hv.1,sub_le_sub_right hv.2 _⟩ x)
      (effective_signed_row_integral_le K _ hK (continuous_const.mul hg) hv.1 x hKM)
    _ = _ := by rw [intervalIntegral.integral_const_mul]

#print axioms effective_nonauto_signed_left_row
end
end JSP960.TrueFourCycle
