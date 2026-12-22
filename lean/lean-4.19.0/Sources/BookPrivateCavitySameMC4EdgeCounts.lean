module

public import BookPrivateCavitySameMC4Path4Count
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem weightedWedge_row (A : V→V→Bool) (hZ : ∀ v,A v v=false) :
    weightedWedge (edgeWeight A)=
      (∑ u, ((observedDegree A u)^2-observedDegree A u))/2 := by
  unfold weightedWedge
  congr 1
  refine Finset.sum_congr rfl fun u _ => ?_
  let f (x : V) := edgeWeight A u x
  have hp (x y : V) :
      (if distinctWedge u x y then edgeWeight A u x*edgeWeight A u y else 0) =
        f x*f y-(if x=y then f x*f y else 0) := by
    by_cases hx : u=x
    · subst x
      simp [f,edgeWeight,hZ,distinctWedge]
    · by_cases hy : u=y
      · subst y
        simp [f,edgeWeight,hZ,distinctWedge]
      · by_cases h : x=y <;> simp [h,hx,hy,f,distinctWedge]
  simp_rw [hp,Finset.sum_sub_distrib,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  have hf : (∑ x,∑ y,f x*f y)=(observedDegree A u)^2 := by
    simp_rw [←Finset.mul_sum,←Finset.sum_mul]
    change observedDegree A u*observedDegree A u=(observedDegree A u)^2
    ring
  rw [hf]
  congr 1
  unfold observedDegree
  refine Finset.sum_congr rfl fun x _ => ?_
  cases h : A u x <;> simp [h,f,edgeWeight]

theorem weightedWedge_physical_formula (A : V→V→Bool)
    (hZ : ∀ v,A v v=false) (hn : 2≤Fintype.card V) :
    let D := ((Fintype.card V:ℝ)-1)*observedDensity A
    weightedWedge (edgeWeight A)=c4GraphWedges (Fintype.card V) D
      (∑ u,(degreeDelta A D u)^2) := by
  dsimp only
  rw [weightedWedge_row A hZ,Finset.sum_sub_distrib,
      degree_sq_sum_eq A _ (observedDegree_centered_zero A hn),
      degree_sum_eq A _ (observedDegree_centered_zero A hn)]
  unfold c4GraphWedges
  ring

theorem sum_exclude_two (f : V→ℝ) (u x : V) (hux : u≠x) :
    (∑ v, if v≠u ∧ v≠x then f v else 0) = (∑ v,f v)-f u-f x := by
  have hp (v : V) : (if v≠u ∧ v≠x then f v else 0) =
    f v-(if u=v then f v else 0)-(if x=v then f v else 0) := by
    by_cases hv : v=u
    · subst v
      simp [hux,Ne.symm hux]
    · by_cases hy : v=x
      · subst v
        simp [hux,Ne.symm hux]
      · simp [hv,hy,Ne.symm hv,Ne.symm hy]
  simp_rw [hp,Finset.sum_sub_distrib,Finset.sum_ite_eq,Finset.mem_univ,ite_true]

omit [DecidableEq V] in
theorem edgeWeight_sum_symm (A : V→V→Bool) (hS : ∀ u v,A u v=A v u) (y : V) :
    (∑ v,edgeWeight A v y)=observedDegree A y := by
  unfold observedDegree
  exact Finset.sum_congr rfl (fun v _ => by simp [edgeWeight,hS v y])

theorem edgeWeight_exclude_two (A : V→V→Bool)
    (hZ : ∀ v,A v v=false) (hS : ∀ u v,A u v=A v u) (u x : V) (hux : u≠x) :
    (∑ v,∑ y,if (v≠u ∧ v≠x) ∧ (y≠u ∧ y≠x) then edgeWeight A v y else 0)=
      (∑ v,observedDegree A v)-2*observedDegree A u-2*observedDegree A x+2*edgeWeight A u x := by
  have hp (v : V) :
      (∑ y,if (v≠u ∧ v≠x) ∧ (y≠u ∧ y≠x) then edgeWeight A v y else 0) =
      if v≠u ∧ v≠x then observedDegree A v-edgeWeight A v u-edgeWeight A v x else 0 := by
    by_cases h : v ≠ u ∧ v ≠ x
    · simpa [h.1,h.2,observedDegree,edgeWeight] using sum_exclude_two (edgeWeight A v) u x hux
    · simp [h]
  simp_rw [hp,sum_exclude_two _ u x hux,Finset.sum_sub_distrib,edgeWeight_sum_symm A hS]
  have hw (a b : V) : edgeWeight A a b=edgeWeight A b a := by simp [edgeWeight,hS a b]
  have hz (v : V) : edgeWeight A v v=0 := by simp [edgeWeight,hZ]
  rw [hz,hz,hw x u]
  ring

omit [Fintype V] in
theorem disjoint_edge_local (A : V→V→Bool) (hZ : ∀ v,A v v=false) (u x v y : V) (hux : u≠x) :
    (if distinctCycle u v x y then edgeWeight A u x*edgeWeight A v y else 0) =
      edgeWeight A u x*(if (v≠u ∧ v≠x) ∧ (y≠u ∧ y≠x) then edgeWeight A v y else 0) := by
  by_cases hvy : v=y
  · subst y
    simp [edgeWeight,hZ,distinctCycle]
  have he : distinctCycle u v x y ↔ (v≠u ∧ v≠x) ∧ (y≠u ∧ y≠x) := by
    unfold distinctCycle
    have uv : u≠v ↔ v≠u := ⟨Ne.symm,Ne.symm⟩
    have uy : u≠y ↔ y≠u := ⟨Ne.symm,Ne.symm⟩
    have xy : x≠y ↔ y≠x := ⟨Ne.symm,Ne.symm⟩
    rw [uv,uy,xy]
    simp [hvy,hux,and_left_comm,and_assoc]
  by_cases h : (v≠u ∧ v≠x) ∧ (y≠u ∧ y≠x)
  · rw [ite_eq_left (he.mpr h),ite_eq_left h]
  · rw [ite_eq_right h,ite_eq_right (fun h' => h (he.mp h')),mul_zero]

theorem weightedDisjoint_center (A : V→V→Bool)
    (hZ : ∀ v,A v v=false) (hS : ∀ u v,A u v=A v u) :
    weightedDisjointPairs (edgeWeight A)=
    (∑ u, ∑ x, edgeWeight A u x*
      ((∑ v,observedDegree A v)-2*observedDegree A u-2*observedDegree A x+2*edgeWeight A u x))/8 := by
  unfold weightedDisjointPairs
  congr 1
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hux : u=x
  · subst x
    simp [edgeWeight,hZ]
  simp_rw [disjoint_edge_local A hZ u x _ _ hux,←Finset.mul_sum]
  rw [edgeWeight_exclude_two A hZ hS u x hux]

theorem weightedDisjoint_physical_formula (A : V→V→Bool)
    (hZ : ∀ v,A v v=false) (hS : ∀ u v,A u v=A v u) (hn : 2≤Fintype.card V) :
    let D := ((Fintype.card V:ℝ)-1)*observedDensity A
    weightedDisjointPairs (edgeWeight A)=c4GraphDisjoint (Fintype.card V) D
      (∑ u,(degreeDelta A D u)^2) := by
  let D := ((Fintype.card V:ℝ)-1)*observedDensity A
  change weightedDisjointPairs (edgeWeight A)=c4GraphDisjoint (Fintype.card V) D
      (∑ u,(degreeDelta A D u)^2)
  have hD : (∑ u,degreeDelta A D u)=0 := observedDegree_centered_zero A hn
  let q := ∑ v,observedDegree A v
  have hp (u x : V) : edgeWeight A u x*(q-2*observedDegree A u-2*observedDegree A x+2*edgeWeight A u x)=
      q*edgeWeight A u x-2*(edgeWeight A u x*observedDegree A u)
        -2*(edgeWeight A u x*observedDegree A x)+2*edgeWeight A u x := by
    cases h : A u x
    · simp [edgeWeight,h]
    · simp [edgeWeight,h]
  rw [weightedDisjoint_center A hZ hS]
  change (∑ u,∑ x,edgeWeight A u x*(q-2*observedDegree A u-2*observedDegree A x+2*edgeWeight A u x))/8=_
  simp_rw [hp,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum]
  have hdegrees : ∀ u, ∑ x,edgeWeight A u x=observedDegree A u := fun _ => rfl
  have hU : (∑ u,∑ x,edgeWeight A u x*observedDegree A u)=∑ u,(observedDegree A u)^2 := by
    simp_rw [←Finset.sum_mul,hdegrees,pow_two]
  have hX : (∑ u,∑ x,edgeWeight A u x*observedDegree A x)=∑ u,(observedDegree A u)^2 := by
    rw [Finset.sum_comm]
    simp_rw [←Finset.sum_mul,edgeWeight_sum_symm A hS,pow_two]
  rw [hU,hX,degree_sq_sum_eq A D hD]
  simp_rw [hdegrees]
  unfold q
  rw [degree_sum_eq A D hD]
  unfold c4GraphDisjoint c4GraphWedges c4GraphMean
  ring

end JSP960.BookPrivateCavity.SameM
