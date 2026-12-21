module

public import BookPrivateCavitySameMC4Path4
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def degreeApply (A : V→V→Bool) (D : ℝ) (z : V) : ℝ :=
  ∑ x,edgeWeight A x z*degreeDelta A D x

noncomputable def degreeApplySq (A : V→V→Bool) (D : ℝ) (z : V) : ℝ :=
  ∑ x,edgeWeight A x z*(degreeDelta A D x)^2

noncomputable def degreeRemainder (A : V→V→Bool) (D : ℝ) : ℝ :=
  (∑ z, ((degreeApply A D z)^2-degreeApplySq A D z))/2

noncomputable def pathMiddleRow (A : V→V→Bool) (z : V) : ℝ :=
  ∑ x, edgeWeight A x z*(observedDegree A x-1)

noncomputable def pathMiddleSq (A : V→V→Bool) (z : V) : ℝ :=
  ∑ x, edgeWeight A x z*(observedDegree A x-1)^2

theorem pathMiddleFour_row_formula (A : V→V→Bool) :
    pathMiddleFour A=(∑ z, ((pathMiddleRow A z)^2-pathMiddleSq A z))/2 := by
  unfold pathMiddleFour pathMiddleRow pathMiddleSq
  congr 1
  refine Finset.sum_congr rfl fun z _ => ?_
  let f (x : V) := edgeWeight A x z*(observedDegree A x-1)
  have hp (x y : V) :
      (if x≠y then edgeWeight A x z*edgeWeight A y z*(observedDegree A x-1)*(observedDegree A y-1) else 0)
      = f x*f y-(if x=y then f x*f y else 0) := by
    by_cases h : x=y
    · subst y
      simp
    · simp [h,f]
      ring
  simp_rw [hp,Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.sum_mul,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true,←pow_two]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold f edgeWeight
  cases h : A x z <;> simp [h]

omit [DecidableEq V] in
theorem degree_sum_eq (A : V→V→Bool) (D : ℝ) (hD : (∑ u,degreeDelta A D u)=0) :
    (∑ u,observedDegree A u)=(Fintype.card V:ℝ)*D := by
  unfold degreeDelta at hD
  rw [Finset.sum_sub_distrib,sub_eq_zero] at hD
  simpa [nsmul_eq_mul] using hD

omit [DecidableEq V] in
theorem degreeApply_sum_eq (A : V→V→Bool) (D : ℝ) (hD : (∑ u,degreeDelta A D u)=0) :
    (∑ z,degreeApply A D z)=∑ u,(degreeDelta A D u)^2 := by
  unfold degreeApply
  rw [Finset.sum_comm]
  simp_rw [←Finset.sum_mul]
  have h (u : V) : (∑ z,edgeWeight A u z)*degreeDelta A D u =
      (degreeDelta A D u)^2+D*degreeDelta A D u := by
    change observedDegree A u*degreeDelta A D u=_
    unfold degreeDelta
    ring
  simp_rw [h,Finset.sum_add_distrib,←Finset.mul_sum,hD,mul_zero,add_zero]

omit [DecidableEq V] in
theorem degreeApply_centered_cov (A : V→V→Bool) (D : ℝ)
    (hS : ∀ u v,A u v=A v u) :
    (∑ z,degreeDelta A D z*degreeApply A D z)=degreeQuad A D := by
  unfold degreeApply degreeQuad
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun x _ => ?_
  have h : edgeWeight A x z=edgeWeight A z x := by simp [edgeWeight,hS x z]
  rw [h]
  ring

omit [DecidableEq V] in
theorem degree_sq_sum_eq (A : V→V→Bool) (D : ℝ) (hD : (∑ u,degreeDelta A D u)=0) :
    (∑ u,(observedDegree A u)^2)=(Fintype.card V:ℝ)*D^2 + ∑ u,(degreeDelta A D u)^2 := by
  have h (u : V) : (observedDegree A u)^2 = D^2+2*D*degreeDelta A D u+(degreeDelta A D u)^2 := by
    unfold degreeDelta
    ring
  simp_rw [h,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    ←Finset.mul_sum,hD,mul_zero,add_zero]

omit [DecidableEq V] in
theorem pathMiddleRow_expand (A : V→V→Bool) (D : ℝ) (hS : ∀ u v,A u v=A v u) (z : V) :
    pathMiddleRow A z=(D-1)*observedDegree A z+degreeApply A D z := by
  have h (x : V) : edgeWeight A x z*(observedDegree A x-1) =
      (D-1)*edgeWeight A z x+edgeWeight A x z*degreeDelta A D x := by
    have h : edgeWeight A z x=edgeWeight A x z := by simp [edgeWeight,hS z x]
    rw [h]
    unfold degreeDelta
    ring
  unfold pathMiddleRow degreeApply
  simp_rw [h,Finset.sum_add_distrib,←Finset.mul_sum]
  rfl

omit [DecidableEq V] in
theorem pathMiddleSq_expand (A : V→V→Bool) (D : ℝ) (hS : ∀ u v,A u v=A v u) (z : V) :
    pathMiddleSq A z=(D-1)^2*observedDegree A z+2*(D-1)*degreeApply A D z+degreeApplySq A D z := by
  have h (x : V) : edgeWeight A x z*(observedDegree A x-1)^2 =
      (D-1)^2*edgeWeight A z x+2*(D-1)*(edgeWeight A x z*degreeDelta A D x)
        +edgeWeight A x z*(degreeDelta A D x)^2 := by
    have h : edgeWeight A z x=edgeWeight A x z := by simp [edgeWeight,hS z x]
    rw [h]
    unfold degreeDelta
    ring
  unfold pathMiddleSq degreeApply degreeApplySq
  simp_rw [h,Finset.sum_add_distrib,←Finset.mul_sum]
  rfl

theorem pathMiddleFour_physical_formula (A : V→V→Bool) (D : ℝ) (hS : ∀ u v,A u v=A v u)
    (hD : (∑ u,degreeDelta A D u)=0) :
    pathMiddleFour A=(D-1)^2*(c4GraphWedges (Fintype.card V) D
      (∑ u,(degreeDelta A D u)^2)+(∑ u,(degreeDelta A D u)^2))
        +(D-1)*degreeQuad A D+degreeRemainder A D := by
  rw [pathMiddleFour_row_formula]
  have hp (z : V) :
      (pathMiddleRow A z)^2-pathMiddleSq A z =
        (D-1)^2*((observedDegree A z)^2-observedDegree A z)
         +2*(D-1)^2*degreeApply A D z
         +2*(D-1)*(degreeDelta A D z*degreeApply A D z)
         +((degreeApply A D z)^2-degreeApplySq A D z) := by
    rw [pathMiddleRow_expand A D hS,pathMiddleSq_expand A D hS]
    unfold degreeDelta
    ring
  simp_rw [hp,Finset.sum_add_distrib,←Finset.mul_sum]
  have h : (∑ z, ((observedDegree A z)^2-observedDegree A z)) =
      (Fintype.card V:ℝ)*D^2+(∑ u,(degreeDelta A D u)^2)-(Fintype.card V:ℝ)*D := by
    rw [Finset.sum_sub_distrib,degree_sq_sum_eq A D hD,degree_sum_eq A D hD]
  rw [h,degreeApply_sum_eq A D hD,degreeApply_centered_cov A D hS]
  unfold degreeRemainder c4GraphWedges
  ring

theorem pathFour_physical_formula (A : V→V→Bool) (hZ : ∀ v,A v v=false)
    (hS : ∀ u v,A u v=A v u) (hT : noTriple A) (hn : 2≤Fintype.card V) :
    let D := ((Fintype.card V:ℝ)-1)*observedDensity A
    weightedPathFour (edgeWeight A)=c4GraphPath4 (Fintype.card V) D
      (∑ u,(degreeDelta A D u)^2) (degreeQuad A D) (degreeRemainder A D) (signedC4 (edgeWeight A)) := by
  dsimp only
  have h := pathFour_plus_C4_middle A hZ hS hT
  rw [pathMiddleFour_physical_formula A _ hS (observedDegree_centered_zero A hn)] at h
  unfold c4GraphPath4
  linarith only [h]

end JSP960.BookPrivateCavity.SameM
