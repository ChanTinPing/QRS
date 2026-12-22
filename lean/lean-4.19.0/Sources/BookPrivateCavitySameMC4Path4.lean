module

public import BookPrivateCavitySameMC4Path3
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def pathMiddleFour (A : V→V→Bool) : ℝ :=
  (∑ z,∑ x,∑ y, if x≠y then
    edgeWeight A x z*edgeWeight A y z*(observedDegree A x-1)*(observedDegree A y-1) else 0)/2

omit [Fintype V] [DecidableEq V] in
theorem pathFour_repeat_only_outer (A : V→V→Bool) (hZ : ∀ v,A v v=false)
    (hS : ∀ u v,A u v=A v u) (hT : noTriple A) (u v x y z : V)
    (ha : A u x=true) (hb : A v y=true) (hc : A x z=true) (hd : A y z=true)
    (hxy : x≠y) (huz : u≠z) (hvz : v≠z) :
    distinctCycle u v x y ∧ (z≠u ∧ z≠v ∧ z≠x ∧ z≠y) ↔ u≠v := by
  have hux : u≠x := fun h => by simp [h,hZ] at ha
  have hvy : v≠y := fun h => by simp [h,hZ] at hb
  have hxz : x≠z := fun h => by simp [h,hZ] at hc
  have hyz : y≠z := fun h => by simp [h,hZ] at hd
  have huy : u≠y := fun h => by
    subst y
    exact hT u x z ha hc ((hS z u).trans hd)
  have hvx : v≠x := fun h => by
    subst x
    exact hT v y z hb hd ((hS z v).trans hc)
  unfold distinctCycle
  simp [hux,huy,hvx,hvy,hxy,Ne.symm huz,Ne.symm hvz,Ne.symm hxz,Ne.symm hyz]

noncomputable def middleFourDistinctOuter (A : V→V→Bool) : ℝ :=
  ∑ u,∑ v,∑ x,∑ y,∑ z, if x≠y ∧ u≠z ∧ v≠z ∧ u≠v then
    edgeWeight A u x*edgeWeight A v y*(edgeWeight A x z*edgeWeight A y z) else 0

noncomputable def middleFourRepeatOuter (A : V→V→Bool) : ℝ :=
  ∑ u,∑ v,∑ x,∑ y,∑ z, if x≠y ∧ u≠z ∧ v≠z ∧ u=v then
    edgeWeight A u x*edgeWeight A v y*(edgeWeight A x z*edgeWeight A y z) else 0

theorem weightedPathFour_middle (A : V→V→Bool) (hZ : ∀ v,A v v=false)
    (hS : ∀ u v,A u v=A v u) (hT : noTriple A) :
    weightedPathFour (edgeWeight A)=middleFourDistinctOuter A/2 := by
  unfold weightedPathFour middleFourDistinctOuter
  congr 1
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
    Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
    Finset.sum_congr rfl fun z _ => ?_
  by_cases ha : A u x=true
  · by_cases hb : A v y=true
    · by_cases hc : A x z=true
      · by_cases hd : A y z=true
        · by_cases h1 : x≠y
          · by_cases h2 : u≠z
            · by_cases h3 : v≠z
              · have he := pathFour_repeat_only_outer A hZ hS hT _ _ _ _ _ ha hb hc hd h1 h2 h3
                by_cases h0 : u≠v
                · rw [ite_eq_left (he.mpr h0),ite_eq_left ⟨h1,h2,h3,h0⟩]
                · rw [ite_eq_right (fun h => h0 (he.mp h)),ite_eq_right (fun h => h0 h.2.2.2)]
              · have h3' : v=z := by simpa using h3
                simp [h1,h2,h3',distinctCycle]
            · have h2' : u=z := by simpa using h2
              simp [h1,h2',distinctCycle]
          · have h1' : x=y := by simpa using h1
            simp [h1',distinctCycle]
        · simp [edgeWeight,hd]
      · simp [edgeWeight,hc]
    · simp [edgeWeight,hb]
  · simp [edgeWeight,ha]

theorem middleFourRepeatOuter_C4 (A : V→V→Bool) (hZ : ∀ v,A v v=false)
    (hS : ∀ u v,A u v=A v u) :
    middleFourRepeatOuter A=8*signedC4 (edgeWeight A) := by
  unfold middleFourRepeatOuter signedC4
  rw [mul_div_cancel₀ _ (by norm_num : (8:ℝ)≠0)]
  let f (u v x y z : V) := if x≠y ∧ u≠z ∧ v≠z ∧ u=v then
    edgeWeight A u x*edgeWeight A v y*(edgeWeight A x z*edgeWeight A y z) else 0
  change (∑ u,∑ v,∑ x,∑ y,∑ z,f u v x y z)=_
  have h₁ (u : V) : (∑ v,∑ x,∑ y,∑ z,f u v x y z)=∑ x,∑ y,∑ z,∑ v,f u v x y z := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_comm]
  simp_rw [h₁]
  have hf (u x y z : V) :
      (∑ v,f u v x y z) = if x≠y ∧ u≠z then
        edgeWeight A u x*edgeWeight A u y*(edgeWeight A x z*edgeWeight A y z) else 0 := by
    have hpt (v : V) : f u v x y z = if u=v then
        (if x≠y ∧ u≠z then edgeWeight A u x*edgeWeight A u y*(edgeWeight A x z*edgeWeight A y z) else 0)
        else 0 := by
      by_cases h : u=v
      · subst v
        simp [f]
      · simp [f,h]
    simp_rw [hpt,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  simp_rw [hf]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun y _ => ?_
  unfold cycleWeight
  have hw (u v : V) : edgeWeight A u v=edgeWeight A v u := by simp [edgeWeight,hS u v]
  rw [hw z y,hw y u]
  have hp : edgeWeight A u x*edgeWeight A x z*edgeWeight A y z*edgeWeight A u y=
      edgeWeight A u x*edgeWeight A u y*(edgeWeight A x z*edgeWeight A y z) := by ring
  rw [hp]
  by_cases ha : A u x=true
  · by_cases hb : A u y=true
    · by_cases hc : A x z=true
      · by_cases hd : A y z=true
        · have hu : u≠x := fun h => by simp [h,hZ] at ha
          have hv : u≠y := fun h => by simp [h,hZ] at hb
          have hx : x≠z := fun h => by simp [h,hZ] at hc
          have hy : z≠y := fun h => by simp [h,hZ] at hd
          have hEq : distinctCycle u x z y ↔ x≠y ∧ u≠z := by
            simp [distinctCycle,hu,hv,hx,hy,and_comm]
          by_cases hm : x≠y ∧ u≠z
          · rw [ite_eq_left hm,ite_eq_left (hEq.mpr hm)]
          · rw [ite_eq_right hm,ite_eq_right (fun h => hm (hEq.mp h))]
        · simp [edgeWeight,hd]
      · simp [edgeWeight,hc]
    · simp [edgeWeight,hb]
  · simp [edgeWeight,ha]

noncomputable def middleFourAllOuter (A : V→V→Bool) : ℝ :=
  ∑ u,∑ v,∑ x,∑ y,∑ z, if x≠y ∧ u≠z ∧ v≠z then
    edgeWeight A u x*edgeWeight A v y*(edgeWeight A x z*edgeWeight A y z) else 0

theorem middleFourAll_split (A : V→V→Bool) :
    middleFourAllOuter A=middleFourDistinctOuter A+middleFourRepeatOuter A := by
  unfold middleFourAllOuter middleFourDistinctOuter middleFourRepeatOuter
  simp_rw [←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
    Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
    Finset.sum_congr rfl fun z _ => ?_
  by_cases h : u=v <;> simp [h]

omit [DecidableEq V] in
theorem middleFour_reindex (f : V→V→V→V→V→ℝ) :
    (∑ u,∑ v,∑ x,∑ y,∑ z,f u v x y z)=∑ z,∑ x,∑ y,∑ u,∑ v,f u v x y z := by
  calc
    _ = ∑ u,∑ v,∑ x,∑ z,∑ y,f u v x y z := by
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
        Finset.sum_congr rfl fun x _ => ?_
      exact Finset.sum_comm
    _ = ∑ u,∑ v,∑ z,∑ x,∑ y,f u v x y z := by
      exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => Finset.sum_comm
    _ = ∑ u,∑ z,∑ v,∑ x,∑ y,f u v x y z := by
      exact Finset.sum_congr rfl fun u _ => Finset.sum_comm
    _ = ∑ z,∑ u,∑ v,∑ x,∑ y,f u v x y z := Finset.sum_comm
    _ = ∑ z,∑ u,∑ x,∑ v,∑ y,f u v x y z := by
      exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun u _ => Finset.sum_comm
    _ = ∑ z,∑ x,∑ u,∑ v,∑ y,f u v x y z := by
      exact Finset.sum_congr rfl fun z _ => Finset.sum_comm
    _ = ∑ z,∑ x,∑ u,∑ y,∑ v,f u v x y z := by
      exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun x _ =>
        Finset.sum_congr rfl fun u _ => Finset.sum_comm
    _ = _ := by exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun x _ => Finset.sum_comm

theorem middleFourAll_count (A : V→V→Bool) (hS : ∀ u v,A u v=A v u) :
    middleFourAllOuter A=2*pathMiddleFour A := by
  unfold middleFourAllOuter pathMiddleFour
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ)≠0)]
  rw [middleFour_reindex]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun x _ =>
    Finset.sum_congr rfl fun y _ => ?_
  by_cases hxy : x=y
  · simp [hxy]
  let f (u : V) : ℝ := if u=z then 0 else edgeWeight A x u
  let g (v : V) : ℝ := if v=z then 0 else edgeWeight A y v
  let W := edgeWeight A x z*edgeWeight A y z
  have h (u v : V) :
      (if x≠y ∧ u≠z ∧ v≠z then
        edgeWeight A u x*edgeWeight A v y*(edgeWeight A x z*edgeWeight A y z) else 0)=
      f u*g v*W := by
    by_cases hu : u=z <;> by_cases hv : v=z <;> simp [hxy,hu,hv,f,g,W,hS u x,hS v y,edgeWeight]
  simp_rw [h,←Finset.sum_mul,←Finset.mul_sum]
  have hs (a b : V) :
      (∑ w : V, if w=b then 0 else edgeWeight A a w) =
      observedDegree A a-edgeWeight A a b := by
    have hp (w : V) : (if w=b then 0 else edgeWeight A a w) =
      edgeWeight A a w-(if b=w then edgeWeight A a w else 0) := by
      by_cases hw : w=b
      · subst w; simp
      · simp [hw,Ne.symm hw]
    simp_rw [hp,Finset.sum_sub_distrib,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
    rfl
  unfold f g W
  rw [hs,←Finset.sum_mul,hs,ite_eq_left hxy]
  cases hx : A x z <;> cases hy : A y z <;> simp [edgeWeight,hx,hy]

theorem pathFour_plus_C4_middle (A : V→V→Bool) (hZ : ∀ v,A v v=false)
    (hS : ∀ u v,A u v=A v u) (hT : noTriple A) :
    weightedPathFour (edgeWeight A)+4*signedC4 (edgeWeight A)=pathMiddleFour A := by
  have h := middleFourAll_split A
  rw [middleFourAll_count A hS,middleFourRepeatOuter_C4 A hZ hS] at h
  rw [weightedPathFour_middle A hZ hS hT]
  linarith only [h]

end JSP960.BookPrivateCavity.SameM
