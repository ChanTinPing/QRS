module

public import TrueFourCycleEffectiveSignedVolterraRowLeft
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix MeasureTheory Finset Set intervalIntegral
open scoped Classical BigOperators Interval
noncomputable section
variable {I : Type*} [Fintype I]

theorem effective_signed_volterra_mul_exp_margin {P δ a b t : ℝ}
    (hP : 0≤P) (hδ : 0≤δ) (ht : t≤b) (hSmall : (P*δ)*(b-a)≤Real.log 2) :
    P*Real.exp ((P*δ)*(t-a))≤2*P := by
  have h := mul_le_mul_of_nonneg_left (sub_le_sub_right ht a) (mul_nonneg hP hδ)
  have H := Real.exp_le_exp.mpr (h.trans hSmall)
  rw [Real.exp_log (by norm_num : 0<(2:ℝ))] at H
  exact (mul_le_mul_of_nonneg_left H hP).trans_eq (mul_comm _ _)

set_option maxHeartbeats 2000000 in
theorem effective_nonauto_signed_left_row_difference (F R U : ℝ→Matrix I I ℝ) {a b P δ : ℝ}
    (hab : a≤b) (hP : 0≤P) (hδ : 0≤δ)
    (hF : ∀ i j,Continuous (fun t=>F t i j))
    (hR : ∀ i j,Continuous (fun t=>R t i j))
    (hU : ∀ i j,Continuous (fun t=>U t i j))
    (hBase : ∀ t∈Set.Icc 0 (b-a),∀ i,rowAbs (F t) i≤P)
    (hPert : ∀ t∈Set.Icc a b,∀ i,rowAbs (R t) i≤δ)
    (hSmall : (P*δ)*(b-a)≤Real.log 2)
    (hDuh : ∀ t∈Set.Icc a b,∀ i j,
      U t i j=F (t-a) i j-(∫ s in a..t,(F (t-s)*R s*U s) i j)) :
    ∀ t∈Set.Icc a b,∀ i,rowAbs (U t-F (t-a)) i≤2*P^2*δ*(t-a) := by
  intro t ht i
  let K := fun s=>F (t-s)*R s*U s
  have hK : ∀ i j,Continuous (fun s=>K s i j) :=
    effective_signed_entry_product_continuous (fun s=>F (t-s)*R s) U
      (effective_signed_entry_product_continuous (fun s=>F (t-s)) R
        (fun x y=>(hF x y).comp (continuous_const.sub continuous_id)) hR) hU
  have hE (s : ℝ) (hs : s∈Set.Icc a b) (j : I) : rowAbs (U s) j≤2*P :=
    (effective_nonauto_signed_left_row F R U hab hP hδ hF hR hU hBase hPert hDuh s hs j).trans
      (effective_signed_volterra_mul_exp_margin hP hδ hs.2 hSmall)
  have hKM (s : ℝ) (hs : s∈Set.Icc a t) : rowAbs (K s) i≤(P*δ)*(2*P) := by
    apply effective_row_budget_matrix_mul (F (t-s)*R s) (U s) (by positivity)
    · exact effective_row_budget_matrix_mul _ _ hδ
        (hBase _ ⟨sub_nonneg.mpr hs.2,by linarith only [ht.2,hs.1]⟩)
        (hPert _ ⟨hs.1,hs.2.trans ht.2⟩)
    · exact hE s ⟨hs.1,hs.2.trans ht.2⟩
  have hEq : rowAbs (U t-F (t-a)) i=∑ j,|∫ s in a..t,K s i j| := by
    unfold rowAbs
    apply Finset.sum_congr rfl
    intro j _
    rw [Matrix.sub_apply,hDuh t ht i j]
    rw [show F (t-a) i j-(∫ s in a..t,K s i j)-F (t-a) i j= -(∫ s in a..t,K s i j) by ring,abs_neg]
  rw [hEq]
  refine (effective_signed_row_integral_le K (fun _=>(P*δ)*(2*P)) hK continuous_const ht.1 i hKM).trans_eq ?_
  simp only [intervalIntegral.integral_const,smul_eq_mul]
  ring

#print axioms effective_nonauto_signed_left_row_difference
end
end JSP960.TrueFourCycle
