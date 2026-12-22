module

public import CriticalQueryTrueResidualForestUniformTripleSupport
@[expose] public section
namespace JSP960.CriticalQuery.Predictable
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def uniformFaceTripleFactor (q : FiniteLaw (Finset V)) (m : ℕ) (S : Finset V)
    (x y z : UniformFaceSites q S) : ℝ :=
  if hy : y.val∈uniformFaceLinkSupport q (insert x.val S) then
    if hz : z.val∈uniformFaceLinkSupport q (insert x.val S) then
      uniformFaceStepMass q m S x*
        (uniformFaceStepMass q m (insert x.val S) ⟨y.val,hy⟩*
          uniformFacePairStep q m (insert x.val S) ⟨y.val,hy⟩ ⟨z.val,hz⟩)
    else 0
  else 0

set_option maxHeartbeats 1250000 in
theorem uniform_face_triple_exact (q : FiniteLaw (Finset V)) (m : ℕ) (S : Finset V)
    (hm : S.card+2<m) (hS : 0<uniformFaceMass q S) (x y z : UniformFaceSites q S) :
    uniformFaceTripleFactor q m S x y z=
      if x=y ∨ x=z ∨ y=z then 0 else
      uniformFaceMass q (insert z.val (insert y.val (insert x.val S)))/
        ((((m-S.card:ℕ):ℝ)*((m-(S.card+1):ℕ):ℝ)*((m-(S.card+2):ℕ):ℝ))*uniformFaceMass q S) := by
  classical
  let R := insert x.val S
  let W := uniformFaceMass q (insert z.val (insert y.val R))
  have hX := (uniform_face_link_support_mem q S _).mp x.property
  have hR : R.card=S.card+1 := card_insert_of_notMem hX.1
  by_cases hXY : x=y
  · subst y
    have hn : x.val∉uniformFaceLinkSupport q (insert x.val S) :=
      fun h=>((uniform_face_link_support_mem q _ _).mp h).1 (mem_insert_self _ _)
    simp only [uniformFaceTripleFactor,dite_eq_right hn,true_or,ite_true]
  by_cases hXZ : x=z
  · subst z
    have hn : x.val∉uniformFaceLinkSupport q (insert x.val S) :=
      fun h=>((uniform_face_link_support_mem q _ _).mp h).1 (mem_insert_self _ _)
    unfold uniformFaceTripleFactor
    split
    · simp only [or_true,true_or,ite_true]
    · simp only [or_true,true_or,ite_true]
  by_cases hYZ : y=z
  · subst z
    unfold uniformFaceTripleFactor
    split
    · simp only [uniformFacePairStep,ite_true,mul_zero,or_true]
    · simp only [or_true,ite_true]
  simp only [hXY,hXZ,hYZ,or_self,ite_false]
  have hy : y.val∉R := by
    have hne : y.val≠x.val := fun h=>hXY (Subtype.ext h.symm)
    simp [R,hne,((uniform_face_link_support_mem q S _).mp y.property).1]
  have hz : z.val∉R := by
    have hne : z.val≠x.val := fun h=>hXZ (Subtype.ext h.symm)
    simp [R,hne,((uniform_face_link_support_mem q S _).mp z.property).1]
  by_cases hWy : 0<uniformFaceMass q (insert y.val R)
  · by_cases hWz : 0<uniformFaceMass q (insert z.val R)
    · have hly := (uniform_face_link_support_mem q R y.val).mpr ⟨hy,hWy⟩
      have hlz := (uniform_face_link_support_mem q R z.val).mpr ⟨hz,hWz⟩
      unfold uniformFaceTripleFactor
      rw [dite_eq_left hly,dite_eq_left hlz,uniform_face_pair_joint_exact q m R
        (by rw [hR]; omega) hX.2]
      have hSub : (⟨y.val,hly⟩ : UniformFaceSites q R)≠⟨z.val,hlz⟩ :=
        fun h=>hYZ (Subtype.ext (congrArg (fun v : UniformFaceSites q R=>v.val) h))
      simp only [ite_eq_right hSub,uniformFaceStepMass,hR,Nat.add_assoc,Nat.reduceAdd,R]
      have hN0 : ((m-S.card:ℕ):ℝ)≠0 := by exact_mod_cast Nat.ne_of_gt (Nat.sub_pos_of_lt (by omega : S.card<m))
      have hN1 : ((m-(S.card+1):ℕ):ℝ)≠0 := by exact_mod_cast Nat.ne_of_gt (Nat.sub_pos_of_lt (by omega : S.card+1<m))
      have hN2 : ((m-(S.card+2):ℕ):ℝ)≠0 := by exact_mod_cast Nat.ne_of_gt (Nat.sub_pos_of_lt hm)
      field_simp [hX.2.ne',hS.ne',hN0,hN1,hN2]
    · have hZ : uniformFaceMass q (insert z.val R)=0 :=
        le_antisymm (le_of_not_gt hWz) (uniform_face_mass_nonneg _ _)
      have hW0 : W=0 := le_antisymm ((uniform_face_mass_antitone q
        (Finset.insert_subset_insert z.val (subset_insert _ _))).trans_eq hZ) (uniform_face_mass_nonneg _ _)
      have hnl : z.val∉uniformFaceLinkSupport q R :=
        fun h=>hWz ((uniform_face_link_support_mem q _ _).mp h).2
      unfold uniformFaceTripleFactor
      rw [dite_eq_left ((uniform_face_link_support_mem q R y.val).mpr ⟨hy,hWy⟩),dite_eq_right hnl]
      change 0=W/_
      rw [hW0,zero_div]
  · have hY : uniformFaceMass q (insert y.val R)=0 :=
      le_antisymm (le_of_not_gt hWy) (uniform_face_mass_nonneg _ _)
    have hW0 : W=0 := le_antisymm ((uniform_face_mass_antitone q
      (subset_insert _ _)).trans_eq hY) (uniform_face_mass_nonneg _ _)
    have hnl : y.val∉uniformFaceLinkSupport q R :=
      fun h=>hWy ((uniform_face_link_support_mem q _ _).mp h).2
    unfold uniformFaceTripleFactor
    rw [dite_eq_right hnl]
    change 0=W/_
    rw [hW0,zero_div]

theorem uniform_face_triple_cycle (q : FiniteLaw (Finset V)) (m : ℕ) (S : Finset V)
    (hm : S.card+2<m) (hS : 0<uniformFaceMass q S) (x y z : UniformFaceSites q S) :
    uniformFaceTripleFactor q m S x y z=uniformFaceTripleFactor q m S y z x := by
  rw [uniform_face_triple_exact q m S hm hS x y z,uniform_face_triple_exact q m S hm hS y z x]
  have he : (x=y ∨ x=z ∨ y=z)↔(y=z ∨ y=x ∨ z=x) := by
    simp only [eq_comm (a:=y) (b:=x),eq_comm (a:=z) (b:=x)]
    tauto
  by_cases h : x=y ∨ x=z ∨ y=z
  · rw [ite_eq_left h,ite_eq_left (he.mp h)]
  · rw [ite_eq_right h,ite_eq_right (fun h'=>h (he.mpr h'))]
    congr 2
    ext a
    simp
    tauto
end
end JSP960.CriticalQuery.Predictable
