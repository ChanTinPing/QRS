module

public import CriticalQueryTrueResidualForestLiftShadowUp
public import CriticalQueryTrueResidualForestGraphicAllLinks
@[expose] public section
namespace JSP960.CriticalQuery.Predictable
open Finset
open scoped Classical
noncomputable section
variable {E : Type*} [Fintype E] [DecidableEq E]

theorem forest_down_mean_flat (F : Finset E→Prop)
    (hDC : ∀ x y : Finset E,y⊆x→F x→F y) (m : ℕ) (hm0 : 0<m)
    (x : ForestLiftTop F m) (f : Finset (E⊕Fin m)→ℝ) :
    pathMean (forestPolarizedDown F hDC m hm0 x) (f ∘ forestShadowLabels)=
      (∑ i∈forestLiftTopLabels x,f ((forestLiftTopLabels x).erase i))/(m:ℝ) := by
  unfold forestPolarizedDown forestLiftDown
  rw [FixedSample.pathMean_mapLaw]
  simp only [pathMean,Function.comp_apply,forest_shadow_erase,
    uniformRosterPoint,ite_mul,zero_mul,←sum_filter,filter_mem_eq_inter,univ_inter,←mul_sum]
  rw [←forestLiftTopLabels,forest_lift_top_labels_card]
  ring

theorem forest_flat_empty_moment (F : Finset E→Prop) (m : ℕ)
    (R : FiniteLaw (ForestLiftTop F m)) (f : Finset (E⊕Fin m)→ℝ) :
    uniformFaceMoment (forestLiftTopFlat F m R) ∅ f=pathMean R (f ∘ forestLiftTopLabels) := by
  unfold uniformFaceMoment
  rw [forest_flat_face_mass,forest_flat_face_num]
  simp [R.total,pathMean,Function.comp_apply]

theorem forest_flat_last_shadow (F : Finset E→Prop)
    (hDC : ∀ x y : Finset E,y⊆x→F x→F y) (m : ℕ) (hm0 : 0<m)
    (R : FiniteLaw (ForestLiftTop F m)) (f : Finset (E⊕Fin m)→ℝ) :
    uniformFaceLastShadow (forestLiftTopFlat F m R) m ∅ f=
      pathMean (forestLiftBottom R (forestPolarizedDown F hDC m hm0)) (f ∘ forestShadowLabels) := by
  unfold uniformFaceLastShadow
  rw [forest_flat_empty_moment]
  simp only [sdiff_empty,card_empty,Nat.sub_zero,Function.comp_apply]
  have he (x : ForestLiftTop F m) := forest_down_mean_flat F hDC m hm0 x f
  have eqF : ((fun T : Finset (E⊕Fin m)=>(∑ i∈T,f (T.erase i))/(m:ℝ)) ∘ forestLiftTopLabels)=
      fun x=>pathMean (forestPolarizedDown F hDC m hm0 x) (f ∘ forestShadowLabels) := funext (fun x=>(he x).symm)
  rw [eqF]
  unfold pathMean
  simp only [forestLiftBottom,forestLiftBottomMass,Function.comp_apply,sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  ring

theorem forest_finite_variance_pair {X : Type*} [Fintype X]
    (q : FiniteLaw X) (f : X→ℝ) :
    (∑ x,∑ y,q.mass x*q.mass y*(f x-f y)^2)=2*finiteVariance q f := by
  have h (x y : X) : q.mass x*q.mass y*(f x-f y)^2=
      (q.mass x*(f x)^2)*q.mass y+q.mass x*(q.mass y*(f y)^2)-
      2*(q.mass x*f x)*(q.mass y*f y) := by ring
  simp_rw [h,sum_sub_distrib,sum_add_distrib,←mul_sum,q.total,mul_one,←sum_mul]
  unfold finiteVariance
  rw [q.total]
  have he : (∑ x,2*(q.mass x*f x))=2*∑ x,q.mass x*f x := (mul_sum _ _ _).symm
  rw [he]
  ring

theorem forest_lift_variance_pair {X Y : Type*} [Fintype X] [Fintype Y]
    (R : FiniteLaw X) (D : X→FiniteLaw Y) (f : X→ℝ) :
    (∑ x,∑ y,∑ x',downUpTripleWeight R D (forestLiftUp R D) x y x'*(f x-f x')^2)=
      2*pathMean (forestLiftBottom R D) (fun y=>finiteVariance (forestLiftUp R D y) f) := by
  unfold pathMean
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro y _
  have h := forest_finite_variance_pair (forestLiftUp R D y) f
  unfold downUpTripleWeight
  simp_rw [forest_lift_up_bayes R D, mul_assoc ((forestLiftBottom R D).mass y),←mul_sum,h]
  ring

theorem forest_lift_gap_from_all_links (F : Finset E→Prop)
    (hDC : ∀ x y : Finset E,y⊆x→F x→F y) (m : ℕ) (hm0 : 0<m)
    (R : FiniteLaw (ForestLiftTop F m))
    (hLinks : ∀ S,S.card+1<m→0<uniformFaceMass (forestLiftTopFlat F m R) S→
       uniformFaceNegative (forestLiftTopFlat F m R) m S)
    (f : ForestLiftTop F m→ℝ) :
    let D := forestPolarizedDown F hDC m hm0
    finiteVariance R f≤((m:ℝ)/2)*∑ x,∑ y,∑ x',
      downUpTripleWeight R D (forestLiftUp R D) x y x'*(f x-f x')^2 := by
  classical
  let D := forestPolarizedDown F hDC m hm0
  let Q := forestLiftTopFlat F m R
  let g := fun T=>if h : ∃ x : ForestLiftTop F m,forestLiftTopLabels x=T then f h.choose else 0
  have hfg : g ∘ forestLiftTopLabels=f := by
    funext x
    have he : ∃ x' : ForestLiftTop F m,forestLiftTopLabels x'=forestLiftTopLabels x := ⟨x,rfl⟩
    change g (forestLiftTopLabels x)=f x
    unfold g
    rw [dif_pos he]
    exact congrArg f (forest_lift_top_labels_injective F m he.choose_spec)
  have hv0 : uniformFaceVariance Q ∅ g=finiteVariance R f := by
    unfold Q uniformFaceVariance
    rw [forest_flat_empty_moment,forest_flat_empty_moment]
    change pathMean R (fun x=>(g (forestLiftTopLabels x))^2)-(pathMean R (g ∘ forestLiftTopLabels))^2=_
    simp_rw [←Function.comp_apply (f:=g) (g:=forestLiftTopLabels),hfg]
    rfl
  have hS : 0<uniformFaceMass Q ∅ := by rw [forest_flat_face_mass]; simp [R.total]
  have hP := uniform_face_poincare_from_all_links Q m (forest_lift_top_flat_supported_rank F m R)
      hLinks ∅ (by simpa) hS g
  rw [hv0,card_empty,Nat.sub_zero,forest_flat_last_shadow F hDC m hm0] at hP
  have hv (y : forestLiftRoster F m) (hy : 0<forestLiftBottomMass R D y) :
      uniformFaceVariance Q (forestShadowLabels y) g=finiteVariance (forestLiftUp R D y) f := by
    unfold Q uniformFaceVariance
    rw [←forest_up_moment_flat F hDC m hm0 R y hy,←forest_up_moment_flat F hDC m hm0 R y hy]
    change pathMean _ (fun x=>(g (forestLiftTopLabels x))^2)-(pathMean _ (g ∘ forestLiftTopLabels))^2=_
    simp_rw [←Function.comp_apply (f:=g) (g:=forestLiftTopLabels),hfg]
    rfl
  have he : pathMean (forestLiftBottom R D)
      ((fun S=>uniformFaceVariance Q S g) ∘ forestShadowLabels)=
      pathMean (forestLiftBottom R D) (fun y=>finiteVariance (forestLiftUp R D y) f) := by
    unfold pathMean
    apply sum_congr rfl
    intro y _
    by_cases hy : 0<forestLiftBottomMass R D y
    · exact congrArg (fun t=>(forestLiftBottom R D).mass y*t) (hv y hy)
    · change forestLiftBottomMass R D y*_=forestLiftBottomMass R D y*_
      rw [le_antisymm (le_of_not_gt hy) (forest_lift_bottom_nonneg R D y),zero_mul,zero_mul]
  change finiteVariance R f≤((m:ℝ)/2)*∑ x,∑ y,∑ x',
      downUpTripleWeight R D (forestLiftUp R D) x y x'*(f x-f x')^2
  rw [forest_lift_variance_pair]
  exact hP.trans_eq (by rw [he]; ring)

end
end JSP960.CriticalQuery.Predictable

