module

public import CriticalQueryTrueResidualForestUniformFacePair
public import CriticalQueryTrueResidualForestGarlandTriple
@[expose] public section
namespace JSP960.CriticalQuery.Predictable
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def uniformFaceUpperSite (q : FiniteLaw (Finset V)) (S : Finset V)
    (x : UniformFaceSites q S) (z : UniformFaceSites q (insert x.val S)) : UniformFaceSites q S :=
  ⟨z.val,uniform_face_link_next_sub q S x z.property⟩

theorem uniform_face_sum_over_lower (q : FiniteLaw (Finset V)) (S : Finset V)
    (x : UniformFaceSites q S) (f : UniformFaceSites q (insert x.val S)→ℝ) :
    (∑ y : UniformFaceSites q S,
        if hy : y.val∈uniformFaceLinkSupport q (insert x.val S) then f ⟨y.val,hy⟩ else 0)=
      ∑ z : UniformFaceSites q (insert x.val S),f z := by
  classical
  let e := uniformFaceUpperSite q S x
  have hE : Function.Injective e := fun a b he=>Subtype.ext (congrArg (fun x : UniformFaceSites q S=>x.val) he)
  let u := fun y : UniformFaceSites q S=>
    if hy : y.val∈uniformFaceLinkSupport q (insert x.val S) then f ⟨y.val,hy⟩ else 0
  have hu (z : UniformFaceSites q (insert x.val S)) : u (e z)=f z := by
    unfold u e uniformFaceUpperSite
    rw [dite_eq_left z.property]
  change (∑ y,u y)=∑ z,f z
  calc
    _ = ∑ y∈univ.image e,u y := by
      symm
      apply Finset.sum_subset (subset_univ _)
      intro y _ hy'
      by_cases hz : y.val∈uniformFaceLinkSupport q (insert x.val S)
      · exact False.elim (hy' (mem_image.mpr ⟨⟨y.val,hz⟩,mem_univ _,rfl⟩))
      · exact dite_eq_right hz
    _ = _ := by rw [sum_image hE.injOn]; exact sum_congr rfl (fun _ _=>hu _)

theorem uniform_face_pair_lower_eq (q : FiniteLaw (Finset V)) (m : ℕ) (S : Finset V)
    (x y : UniformFaceSites q S) :
    uniformFacePairStep q m S x y =
      if hy : y.val∈uniformFaceLinkSupport q (insert x.val S) then
        uniformFaceStepMass q m (insert x.val S) ⟨y.val,hy⟩ else 0 := by
  classical
  have hX := (uniform_face_link_support_mem q S _).mp x.property
  have hCard : (insert x.val S).card=S.card+1 := card_insert_of_notMem hX.1
  by_cases he : x=y
  · subst y
    simp [uniform_face_link_support_mem,uniformFacePairStep]
  · have hy := ((uniform_face_link_support_mem q S _).mp y.property).1
    have hne : y.val≠x.val := fun h=>he (Subtype.ext h.symm)
    by_cases hP : 0<uniformFaceMass q (insert y.val (insert x.val S))
    · have hIn := (uniform_face_link_support_mem q (insert x.val S) y.val).mpr
          ⟨by simp [hne,hy],hP⟩
      simp [uniformFacePairStep,uniformFaceStepMass,he,hIn,hCard]
    · have hNot : y.val∉uniformFaceLinkSupport q (insert x.val S) :=
          fun h=>(hP (((uniform_face_link_support_mem q _ _).mp h).2))
      simp [uniformFacePairStep,he,hNot,le_antisymm (le_of_not_gt hP) (uniform_face_mass_nonneg _ _)]

end
end JSP960.CriticalQuery.Predictable
