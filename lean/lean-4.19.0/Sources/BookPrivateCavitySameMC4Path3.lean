module

public import BookPrivateCavitySameMC4ExactCancellation
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def edgeWeight (A : V→V→Bool) (x y : V) : ℝ := if A x y then 1 else 0

def noTriple (A : V→V→Bool) : Prop :=
  ∀ x y z,A x y=true → A y z=true → A z x=true → False

noncomputable def pathThreeCount (A : V→V→Bool) : ℝ :=
  (∑ u,∑ v,∑ x,∑ y, if distinctCycle u v x y then
     edgeWeight A u v*edgeWeight A u x*edgeWeight A v y else 0)/2

omit [Fintype V] in
theorem pathThree_indicator (A : V→V→Bool) (hdiag : ∀ v,A v v=false)
    (hS : ∀ u v,A u v=A v u) (hT : noTriple A) (u v x y : V) :
    (if distinctCycle u v x y then edgeWeight A u v*edgeWeight A u x*edgeWeight A v y else 0) =
      edgeWeight A u v*(if x=v then 0 else edgeWeight A u x)*(if y=u then 0 else edgeWeight A v y) := by
  by_cases h1 : A u v=true
  · by_cases h2 : A u x=true
    · by_cases h3 : A v y=true
      · have huv : u≠v := fun h => by simp [h,hdiag] at h1
        have hux : u≠x := fun h => by simp [h,hdiag] at h2
        have hvy : v≠y := fun h => by simp [h,hdiag] at h3
        have hxy : x≠y := fun h => by
          subst y
          have hx : A x u=true := (hS x u).trans h2
          exact hT u v x h1 h3 hx
        have hiff : distinctCycle u v x y ↔ x≠v ∧ y≠u := by
          unfold distinctCycle
          have hs₁ : u≠y ↔ y≠u := ⟨Ne.symm,Ne.symm⟩
          have hs₂ : v≠x ↔ x≠v := ⟨Ne.symm,Ne.symm⟩
          simp [huv,hux,hvy,hxy,hs₁,hs₂,and_comm]
        by_cases hx : x=v <;> by_cases hy : y=u <;> simp [edgeWeight,h1,h2,h3,hiff,distinctCycle,huv,hux,hvy,hxy,hx,hy,Ne.symm]
      · simp [edgeWeight,h1,h2,h3]
    · simp [edgeWeight,h1,h2]
  · simp [edgeWeight,h1]

theorem pathThree_count_by_center (A : V→V→Bool) (hdiag : ∀ v,A v v=false)
    (hS : ∀ u v,A u v=A v u) (hT : noTriple A) :
    pathThreeCount A =
      (∑ u,∑ v,edgeWeight A u v*(observedDegree A u-1)*(observedDegree A v-1))/2 := by
  unfold pathThreeCount
  congr 1
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  simp_rw [pathThree_indicator A hdiag hS hT]
  have hs (a b : V) :
      (∑ w : V, if w=b then 0 else edgeWeight A a w) =
      observedDegree A a-edgeWeight A a b := by
    have hp (w : V) : (if w=b then 0 else edgeWeight A a w) =
      edgeWeight A a w - (if b=w then edgeWeight A a w else 0) := by
      by_cases hw : w=b
      · subst w; simp
      · simp [hw,Ne.symm hw]
    simp_rw [hp,Finset.sum_sub_distrib,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
    rfl
  let f (x : V) := if x=v then 0 else edgeWeight A u x
  let g (y : V) := if y=u then 0 else edgeWeight A v y
  change (∑ x,∑ y,edgeWeight A u v*f x*g y)=_
  have hsep : (∑ x,∑ y,edgeWeight A u v*f x*g y)=
      edgeWeight A u v*(∑ x,f x)*(∑ y,g y) := by
    simp_rw [←Finset.mul_sum,←Finset.sum_mul]
    rw [←Finset.mul_sum]
  rw [hsep]
  change edgeWeight A u v*(∑ x,if x=v then 0 else edgeWeight A u x)*
    (∑ y,if y=u then 0 else edgeWeight A v y)=_
  rw [hs,hs]
  by_cases hv : A u v=true
  · have huv : A v u=true := (hS v u).trans hv
    simp [edgeWeight,hv,huv]
  · simp [edgeWeight,hv]

noncomputable def degreeDelta (A : V→V→Bool) (D : ℝ) (u : V) := observedDegree A u-D

noncomputable def degreeQuad (A : V→V→Bool) (D : ℝ) : ℝ :=
  ∑ u,∑ v,edgeWeight A u v*degreeDelta A D u*degreeDelta A D v

theorem pathThree_physical_formula (A : V→V→Bool)
    (hZ : ∀ v,A v v=false) (hS : ∀ u v,A u v=A v u) (hT : noTriple A)
    (hn : 2≤Fintype.card V) :
    let D := ((Fintype.card V:ℝ)-1)*observedDensity A
    pathThreeCount A=c4GraphPath3 (Fintype.card V) D
      (∑ u,(degreeDelta A D u)^2) (degreeQuad A D) := by
  let D := ((Fintype.card V:ℝ)-1)*observedDensity A
  change pathThreeCount A=c4GraphPath3 (Fintype.card V) D
    (∑ u,(degreeDelta A D u)^2) (degreeQuad A D)
  have hU : ∀ u,∑ v,edgeWeight A u v=observedDegree A u := fun _ => rfl
  have hZeta : ∑ u,degreeDelta A D u=0 := observedDegree_centered_zero A hn
  have hDU : (∑ u, observedDegree A u)=(Fintype.card V:ℝ)*D := by
    unfold degreeDelta at hZeta
    rw [Finset.sum_sub_distrib,sub_eq_zero] at hZeta
    simpa [nsmul_eq_mul] using hZeta
  have hDV : (∑ u,degreeDelta A D u*observedDegree A u)=∑ u,(degreeDelta A D u)^2 := by
    have h (u : V) : degreeDelta A D u*observedDegree A u=
        (degreeDelta A D u)^2+D*degreeDelta A D u := by unfold degreeDelta; ring
    simp_rw [h,Finset.sum_add_distrib,←Finset.mul_sum,hZeta,mul_zero,add_zero]
  have hW₁ : (∑ u,∑ v,edgeWeight A u v*degreeDelta A D u)=∑ u,(degreeDelta A D u)^2 := by
    simp_rw [←Finset.sum_mul,hU]
    simpa only [mul_comm] using hDV
  have hW₂ : (∑ u,∑ v,edgeWeight A u v*degreeDelta A D v)=∑ u,(degreeDelta A D u)^2 := by
    rw [Finset.sum_comm]
    apply Eq.trans _ hW₁
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    simp [edgeWeight,hS v u]
  rw [pathThree_count_by_center A hZ hS hT]
  have hp (u v : V) : edgeWeight A u v*(observedDegree A u-1)*(observedDegree A v-1) =
      (D-1)^2*edgeWeight A u v+(D-1)*(edgeWeight A u v*degreeDelta A D u)
        +(D-1)*(edgeWeight A u v*degreeDelta A D v)
        +edgeWeight A u v*degreeDelta A D u*degreeDelta A D v := by
    unfold degreeDelta
    ring
  simp_rw [hp,Finset.sum_add_distrib,←Finset.mul_sum,hU,hDU,hW₁,hW₂]
  unfold c4GraphPath3 c4GraphMean degreeQuad
  ring

end JSP960.BookPrivateCavity.SameM
