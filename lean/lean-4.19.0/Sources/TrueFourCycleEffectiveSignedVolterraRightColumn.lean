module

public import TrueFourCycleEffectiveSignedVolterraRowLeft
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix MeasureTheory Finset Set intervalIntegral
open scoped Classical BigOperators Interval
noncomputable section
variable {I : Type*} [Fintype I]

set_option maxHeartbeats 1700000 in
theorem effective_nonauto_signed_right_column (F R U : ℝ→Matrix I I ℝ) {a b P δ : ℝ}
    (hab : a≤b) (hP : 0≤P) (hδ : 0≤δ)
    (hF : ∀ i j,Continuous (fun t=>F t i j))
    (hR : ∀ i j,Continuous (fun t=>R t i j))
    (hU : ∀ i j,Continuous (fun t=>U t i j))
    (hBase : ∀ t∈Set.Icc 0 (b-a),∀ i,columnAbs (F t) i≤P)
    (hPert : ∀ t∈Set.Icc a b,∀ i,columnAbs (R t) i≤δ)
    (hDuh : ∀ t∈Set.Icc a b,∀ i j,
      U t i j=F (t-a) i j-(∫ s in a..t,(U s*R s*F (t-s)) i j)) :
    ∀ t∈Set.Icc a b,∀ i,columnAbs (U t) i≤P*Real.exp ((P*δ)*(t-a)) := by
  let Ft := fun t=>(F t)ᵀ
  let Rt := fun t=>(R t)ᵀ
  let Ut := fun t=>(U t)ᵀ
  have H := effective_nonauto_signed_left_row Ft Rt Ut hab hP hδ
    (fun i j=>hF j i) (fun i j=>hR j i) (fun i j=>hU j i)
    (fun t ht j=>hBase t ht j) (fun t ht j=>hPert t ht j) ?_
  · intro t ht i
    exact H t ht i
  · intro t ht i j
    change U t j i=F (t-a) j i-(∫ s in a..t,(Ft (t-s)*Rt s*Ut s) i j)
    rw [hDuh t ht j i]
    congr 1
    apply intervalIntegral.integral_congr
    intro s _
    unfold Ft Rt Ut
    change (U s*R s*F (t-s)) j i=((F (t-s))ᵀ*(R s)ᵀ*(U s)ᵀ) i j
    rw [←Matrix.transpose_mul,←Matrix.transpose_mul,Matrix.transpose_apply,mul_assoc]

#print axioms effective_nonauto_signed_right_column
end
end JSP960.TrueFourCycle
