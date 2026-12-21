module

public import TerminalEdgeMassNativePrefixHilbertSupportedConvolution
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Set Finset MeasureTheory intervalIntegral NormedSpace
open JSP960.BookPrivateCavity
open scoped BigOperators Classical
noncomputable section

private theorem norm_add_three_sq {V : Type*} [NormedAddCommGroup V] (x y z : V) :
    ‖x+y+z‖^2≤3*(‖x‖^2+‖y‖^2+‖z‖^2) := by
  have H := (norm_add_le (x+y) z).trans (add_le_add_right (norm_add_le x y) _)
  refine (pow_le_pow_left₀ (norm_nonneg _) H 2).trans ?_
  nlinarith only [sq_nonneg (‖x‖-‖y‖),sq_nonneg (‖y‖-‖z‖),sq_nonneg (‖z‖-‖x‖)]

theorem degree_gate_refined_cavity_kernel {α τ : Type*} [Fintype α]
    (T : Finset τ) (A : EucOp α) (S B δ : ℝ) (hS : 0≤S) (hB : 0≤B) (_hδ : 0≤δ)
    (I : τ→EuclideanSpace ℝ α)
    (J K R : τ→ℝ→EuclideanSpace ℝ α) (F : τ→ℝ→EuclideanSpace ℝ α)
    (E : ℝ→EucOp α)
    (hJc : ∀ τ∈T,Continuous (J τ)) (hKc : ∀ τ∈T,Continuous (K τ))
    (hRc : ∀ τ∈T,Continuous (R τ)) (hEc : Continuous E)
    (hInit : ∀ τ∈T,J τ 0=K τ 0)
    (hJ : ∀ τ∈T,∀ s∈Set.Ioo 0 S,
      HasDerivAt (J τ) ((-A) (J τ s)+F τ s+(E s (I τ)-E s (J τ s)+R τ s)) s)
    (hK : ∀ τ∈T,∀ s∈Set.Ioo 0 S,HasDerivAt (K τ) ((-A) (K τ s)+F τ s) s)
    (hOp : ∀ t∈Set.Icc 0 S,‖exp ℝ ((-t) • A)‖≤B)
    (hE : ∀ t∈Set.Icc 0 S,‖E t‖≤δ)
    (L J₀ R₀ K₀ EA AE : ℝ)
    (hL : ∀ t∈Set.Icc 0 S,(∑ j∈T,‖E t (I j)‖^2)≤L)
    (hJ₀ : ∀ t∈Set.Icc 0 S,(∑ j∈T,‖J j t‖^2)≤J₀)
    (hR₀ : ∀ t∈Set.Icc 0 S,(∑ j∈T,‖R j t‖^2)≤R₀)
    (hK₀ : ∀ t∈Set.Icc 0 S,(∑ j∈T,‖K j t-t • A (I j)‖^2)≤K₀)
    (hEA : ∀ t∈Set.Icc 0 S,(∑ j∈T,‖E t (A (I j))‖^2)≤EA)
    (hAE : ∀ t∈Set.Icc 0 S,(∑ j∈T,‖A (E t (I j))‖^2)≤AE)
    (hEA0 : 0≤EA) :
    let C := S^2*B^2*(3*(L+δ^2*J₀+R₀))
    (∑ j∈T,‖J j S-K j S-(∫ t in (0:ℝ)..S,E t (I j))‖^2)≤
      2*(S^2*B^2*(2*(3*(δ^2*C+δ^2*K₀+S^2*EA)+R₀)))+2*(S^4*B^2*AE) := by
  intro C
  have hExp (t : ℝ) (ht : t∈Set.Icc 0 S) : ‖exp ℝ (t • (-A))‖≤B := by
    simpa only [smul_neg,←neg_smul] using hOp t ht
  have hOpF (t : ℝ) (ht : t∈Set.Icc 0 S) (D : τ→EuclideanSpace ℝ α) :
      (∑ j∈T,‖E t (D j)‖^2)≤δ^2*(∑ j∈T,‖D j‖^2) := by
    rw [mul_sum]
    apply sum_le_sum
    intro j _
    exact (pow_le_pow_left₀ (norm_nonneg _) (((E t).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hE t ht) (norm_nonneg _))) 2).trans_eq (mul_pow _ _ 2)
  let G (j : τ) (t : ℝ) := E t (I j)-E t (J j t)+R j t
  have hGc (j : τ) (hj : j∈T) : Continuous (G j) :=
    ((hEc.clm_apply continuous_const).sub (hEc.clm_apply (hJc j hj))).add (hRc j hj)
  have hG (t : ℝ) (ht : t∈Set.Icc 0 S) : (∑ j∈T,‖G j t‖^2)≤3*(L+δ^2*J₀+R₀) := by
    have hT := sum_le_sum (s:=T) (fun j (_ : j∈T)=>norm_add_three_sq (E t (I j)) (-E t (J j t)) (R j t))
    simp only [←sub_eq_add_neg,norm_neg,←mul_sum,sum_add_distrib] at hT
    exact hT.trans (mul_le_mul_of_nonneg_left (add_le_add
      (add_le_add (hL t ht) ((hOpF t ht (fun j=>J j t)).trans
        (mul_le_mul_of_nonneg_left (hJ₀ t ht) (sq_nonneg _)))) (hR₀ t ht)) (by norm_num))
  have hCoarse (t : ℝ) (ht : t∈Set.Icc 0 S) :
      (∑ j∈T,‖J j t-K j t‖^2)≤C := by
    have H := degree_gate_frobenius_duhamel T (-A) t B (3*(L+δ^2*J₀+R₀)) ht.1 hB J K F G
      (fun j hj=>(hJc j hj).continuousOn) (fun j hj=>(hKc j hj).continuousOn) hGc hInit
      (fun j hj s hs=>hJ j hj s ⟨hs.1,hs.2.trans_le ht.2⟩)
      (fun j hj s hs=>hK j hj s ⟨hs.1,hs.2.trans_le ht.2⟩)
      (fun x hx=>hExp x ⟨hx.1,hx.2.trans ht.2⟩) (fun x hx=>hG x ⟨hx.1,hx.2.trans ht.2⟩)
    have hPos : 0≤3*(L+δ^2*J₀+R₀) := (sum_nonneg fun _ _=>sq_nonneg _).trans (hG t ht)
    exact H.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht.1 ht.2 2) (sq_nonneg _)) hPos)
  have hSmall (t : ℝ) (ht : t∈Set.Icc 0 S) :
      (∑ j∈T,‖E t (J j t)‖^2)≤3*(δ^2*C+δ^2*K₀+S^2*EA) := by
    have hEq (j : τ) :
        E t (J j t)=E t (J j t-K j t)+E t (K j t-t • A (I j))+t • E t (A (I j)) := by
      simp only [map_sub,map_smul]
      abel
    have hU := sum_le_sum (s:=T) (fun j (_ : j∈T)=>
      norm_add_three_sq (E t (J j t-K j t)) (E t (K j t-t • A (I j))) (t • E t (A (I j))))
    have hU' : (∑ j∈T,‖E t (J j t)‖^2)≤
      3*((∑ j∈T,‖E t (J j t-K j t)‖^2)+(∑ j∈T,‖E t (K j t-t • A (I j))‖^2)+
      t^2*(∑ j∈T,‖E t (A (I j))‖^2)) := by
      simp only [←hEq,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1,mul_pow,←mul_sum,sum_add_distrib] at hU
      exact hU
    exact hU'.trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add
      ((hOpF t ht (fun j=>J j t-K j t)).trans (mul_le_mul_of_nonneg_left (hCoarse t ht) (sq_nonneg _)))
      ((hOpF t ht (fun j=>K j t-t • A (I j))).trans (mul_le_mul_of_nonneg_left (hK₀ t ht) (sq_nonneg _))))
      ((mul_le_mul_of_nonneg_left (hEA t ht) (sq_nonneg _)).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht.1 ht.2 2) hEA0))) (by norm_num))
  let K' (j : τ) (t : ℝ) := K j t+degreeGateLinearConvolution (-A) (fun s=>E s (I j)) t
  have hK' (j : τ) (hj : j∈T) (s : ℝ) (hs : s∈Set.Ioo 0 S) :
      HasDerivAt (K' j) ((-A) (K' j s)+(F j s+E s (I j))) s := by
    convert (hK j hj s hs).add (degree_gate_linear_convolution_deriv (-A) _
      (hEc.clm_apply continuous_const) s) using 1
    simp only [K',map_add]
    abel
  have hK'c (j : τ) (hj : j∈T) : ContinuousOn (K' j) (Set.Icc 0 S) := by
    apply (hKc j hj).continuousOn.add
    exact (continuous_iff_continuousAt.mpr (fun s=>
      (degree_gate_linear_convolution_deriv (-A) _ (hEc.clm_apply continuous_const) s).continuousAt)).continuousOn
  let G' (j : τ) (t : ℝ) := -E t (J j t)+R j t
  have hJ' (j : τ) (hj : j∈T) (s : ℝ) (hs : s∈Set.Ioo 0 S) :
      HasDerivAt (J j) ((-A) (J j s)+(F j s+E s (I j))+G' j s) s := by
    convert hJ j hj s hs using 1
    simp only [G',sub_eq_add_neg]
    abel
  have hG'c (j : τ) (hj : j∈T) : Continuous (G' j) :=
    (hEc.clm_apply (hJc j hj)).neg.add (hRc j hj)
  have hG' (t : ℝ) (ht : t∈Set.Icc 0 S) :
      (∑ j∈T,‖G' j t‖^2)≤2*(3*(δ^2*C+δ^2*K₀+S^2*EA)+R₀) := by
    have hP (j : τ) : ‖G' j t‖^2≤2*(‖E t (J j t)‖^2+‖R j t‖^2) := by
      have H₀ := norm_add_le (-E t (J j t)) (R j t)
      rw [norm_neg] at H₀
      exact (pow_le_pow_left₀ (norm_nonneg _) H₀ 2).trans (by
        nlinarith only [sq_nonneg (‖E t (J j t)‖-‖R j t‖)])
    refine (sum_le_sum fun j _=>hP j).trans ?_
    simp only [←mul_sum,sum_add_distrib]
    exact mul_le_mul_of_nonneg_left (add_le_add (hSmall t ht) (hR₀ t ht)) (by norm_num)
  have hPrecise := degree_gate_frobenius_duhamel T (-A) S B _ hS hB J K' (fun j s=>F j s+E s (I j)) G'
    (fun j hj=>(hJc j hj).continuousOn) hK'c hG'c
    (fun j hj=>by simp [K', degreeGateLinearConvolution,hInit j hj]) hJ' hK' hExp hG'
  have hU := degree_gate_convolution_remove_semigroup_frobenius T A S B AE hS hB
    (fun j t=>E t (I j)) (fun _ _=>hEc.clm_apply continuous_const) hOp hAE
  have hFin (j : τ) :
      ‖J j S-K j S-(∫ t in (0:ℝ)..S,E t (I j))‖^2≤
        2*(‖J j S-K' j S‖^2+
          ‖degreeGateLinearConvolution (-A) (fun t=>E t (I j)) S-(∫ t in (0:ℝ)..S,E t (I j))‖^2) := by
    rw [show J j S-K j S-(∫ t in (0:ℝ)..S,E t (I j))=(J j S-K' j S)+
        (degreeGateLinearConvolution (-A) (fun t=>E t (I j)) S-(∫ t in (0:ℝ)..S,E t (I j))) by dsimp [K']; abel]
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans (by
      nlinarith only [sq_nonneg (‖J j S-K' j S‖-
          ‖degreeGateLinearConvolution (-A) (fun t=>E t (I j)) S-(∫ t in (0:ℝ)..S,E t (I j))‖)])
  refine (sum_le_sum (fun j _=>hFin j)).trans ?_
  simp only [←mul_sum,sum_add_distrib]
  exact (mul_le_mul_of_nonneg_left (add_le_add hPrecise hU) (by norm_num)).trans_eq (by ring)

#print axioms degree_gate_refined_cavity_kernel
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
