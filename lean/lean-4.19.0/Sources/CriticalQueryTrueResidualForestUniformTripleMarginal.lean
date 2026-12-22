module

public import CriticalQueryTrueResidualForestUniformTripleLaw
@[expose] public section
namespace JSP960.CriticalQuery.Predictable
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem uniform_face_triple_pair_marginal (q : FiniteLaw (Finset V)) (m : ℕ)
    (hr : ∀ T,0<q.mass T→T.card=m) (S : Finset V)
    (hm : S.card+2<m) (x y : UniformFaceSites q S) :
    (∑ z,uniformFaceTripleFactor q m S x y z)=
      uniformFaceStepMass q m S x*uniformFacePairStep q m S x y := by
  classical
  let R := insert x.val S
  have hX := (uniform_face_link_support_mem q S _).mp x.property
  have hR : R.card=S.card+1 := card_insert_of_notMem hX.1
  by_cases hy : y.val∈uniformFaceLinkSupport q R
  · let y' : UniformFaceSites q R := ⟨y.val,hy⟩
    unfold uniformFaceTripleFactor
    simp only [dite_eq_left (show y.val∈uniformFaceLinkSupport q (insert x.val S) from hy)]
    have h := uniform_face_sum_over_lower q S x (fun z : UniformFaceSites q R=>
      uniformFaceStepMass q m S x*(uniformFaceStepMass q m R y'*uniformFacePairStep q m R y' z))
    rw [h,uniform_face_pair_lower_eq q m S x y,dite_eq_left hy]
    simp only [←mul_sum]
    rw [uniform_face_pair_rows q m hr R (by rw [hR]; omega),mul_one]
  · unfold uniformFaceTripleFactor
    rw [uniform_face_pair_lower_eq q m S x y]
    simp [hy,R]

set_option maxHeartbeats 1000000 in
theorem uniform_face_link_triple_conditional (q : FiniteLaw (Finset V)) (m : ℕ)
    (S : Finset V) (x : UniformFaceSites q S) (g : UniformFaceSites q S→ℝ) :
    (∑ y,∑ z,uniformFaceTripleFactor q m S x y z*g y*g z)=
      uniformFaceStepMass q m S x*(∑ y : UniformFaceSites q (insert x.val S),
        ∑ z : UniformFaceSites q (insert x.val S),
          uniformFaceStepMass q m (insert x.val S) y*uniformFacePairStep q m (insert x.val S) y z*
            g (uniformFaceUpperSite q S x y)*g (uniformFaceUpperSite q S x z)) := by
  classical
  let R := insert x.val S
  let e := uniformFaceUpperSite q S x
  let p := uniformFaceStepMass q m S x
  let v := uniformFaceStepMass q m R
  let P := uniformFacePairStep q m R
  let D := fun (y z : UniformFaceSites q R)=>p*(v y*P y z)*g (e y)*g (e z)
  have hRow (y : UniformFaceSites q S) :
      (∑ z,uniformFaceTripleFactor q m S x y z*g y*g z)=
        if hy : y.val∈uniformFaceLinkSupport q R then ∑ z,D ⟨y.val,hy⟩ z else 0 := by
    by_cases hy : y.val∈uniformFaceLinkSupport q R
    · rw [dite_eq_left hy]
      let y' : UniformFaceSites q R := ⟨y.val,hy⟩
      have hEy : e y'=y := rfl
      calc
        _ = ∑ z : UniformFaceSites q S,
            if hz : z.val∈uniformFaceLinkSupport q R then D y' ⟨z.val,hz⟩ else 0 := by
          apply sum_congr rfl
          intro z _
          unfold uniformFaceTripleFactor
          rw [dite_eq_left hy]
          split
          · unfold D
            rw [hEy,show e ⟨z.val,‹z.val∈uniformFaceLinkSupport q R›⟩=z from rfl]
          · ring
        _ = _ := uniform_face_sum_over_lower q S x (D y')
    · rw [dite_eq_right hy]
      unfold uniformFaceTripleFactor
      simp [hy,R]
  simp_rw [hRow]
  rw [uniform_face_sum_over_lower q S x (fun y=>∑ z,D y z)]
  simp only [D,mul_sum]
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro z _
  ring

theorem uniform_face_link_apply_lower_mean (q : FiniteLaw (Finset V)) (m : ℕ)
    (S : Finset V) (x : UniformFaceSites q S) (g : UniformFaceSites q S→ℝ) :
    forestLinkApply (uniformFacePairStep q m S) g x=
      forestLinkMean (uniformFaceStepMass q m (insert x.val S)) (g∘uniformFaceUpperSite q S x) := by
  classical
  unfold forestLinkApply forestLinkMean
  rw [←uniform_face_sum_over_lower q S x]
  apply sum_congr rfl
  intro y _
  rw [uniform_face_pair_lower_eq q m S x y]
  by_cases h : y.val∈uniformFaceLinkSupport q (insert x.val S)
  · simp only [dite_eq_left h,Function.comp_apply,show uniformFaceUpperSite q S x ⟨y.val,h⟩=y from rfl]
  · simp only [dite_eq_right h,zero_mul]

end
end JSP960.CriticalQuery.Predictable
