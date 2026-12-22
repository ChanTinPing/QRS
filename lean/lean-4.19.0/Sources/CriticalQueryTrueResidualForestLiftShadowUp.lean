module

public import CriticalQueryTrueResidualForestLiftShadowMass
public import CriticalQueryTrueResidualForestUniformLastShadow
@[expose] public section
namespace JSP960.CriticalQuery.Predictable
open Finset
open scoped Classical
noncomputable section
variable {E : Type*} [Fintype E] [DecidableEq E]

theorem forest_flat_face_num (F : Finset E→Prop) (m : ℕ)
    (R : FiniteLaw (ForestLiftTop F m)) (S : Finset (E⊕Fin m))
    (f : Finset (E⊕Fin m)→ℝ) :
    (∑ T,if S⊆T then (forestLiftTopFlat F m R).mass T*f T else 0)=
      ∑ x,if S⊆forestLiftTopLabels x then R.mass x*f (forestLiftTopLabels x) else 0 := by
  have h := FixedSample.pathMean_mapLaw R forestLiftTopLabels (fun T=>if S⊆T then f T else 0)
  simpa [forestLiftTopFlat,pathMean,Function.comp_apply,mul_ite] using h

theorem forest_flat_face_mass (F : Finset E→Prop) (m : ℕ)
    (R : FiniteLaw (ForestLiftTop F m)) (S : Finset (E⊕Fin m)) :
    uniformFaceMass (forestLiftTopFlat F m R) S=
      ∑ x,if S⊆forestLiftTopLabels x then R.mass x else 0 := by
  simpa [uniformFaceMass] using forest_flat_face_num F m R S (fun _=>1)

theorem forest_up_moment_flat (F : Finset E→Prop)
    (hDC : ∀ x y : Finset E,y⊆x→F x→F y) (m : ℕ) (hm0 : 0<m)
    (R : FiniteLaw (ForestLiftTop F m)) (y : forestLiftRoster F m)
    (hy : 0<forestLiftBottomMass R (forestPolarizedDown F hDC m hm0) y)
    (f : Finset (E⊕Fin m)→ℝ) :
    pathMean (forestLiftUp R (forestPolarizedDown F hDC m hm0) y)
       (f ∘ forestLiftTopLabels)=
      uniformFaceMoment (forestLiftTopFlat F m R) (forestShadowLabels y) f := by
  let S := forestShadowLabels y
  let D := forestPolarizedDown F hDC m hm0
  have hcard : S.card=m-1 := by
    by_contra hN
    have he : forestLiftBottomMass R D y=0 := by
      unfold forestLiftBottomMass
      simp [D,forest_polarized_down_shadow_mass,S,hN]
    exact hy.ne' he
  have hq (x : ForestLiftTop F m) :
      R.mass x*(D x).mass y=
       (if S⊆forestLiftTopLabels x then R.mass x else 0)/(m:ℝ) := by
    unfold D
    rw [forest_polarized_down_shadow_mass]
    change R.mass x*(if S⊆forestLiftTopLabels x ∧ S.card=m-1 then 1/(m:ℝ) else 0)=_
    simp only [hcard,and_true]
    split_ifs <;> ring
  have hBottom : forestLiftBottomMass R D y=
      uniformFaceMass (forestLiftTopFlat F m R) S/(m:ℝ) := by
    rw [forest_flat_face_mass,forestLiftBottomMass]
    simp_rw [hq]
    rw [sum_div]
  change pathMean (forestLiftUp R D y) _=_
  change 0<forestLiftBottomMass R D y at hy
  have hm : (m:ℝ)≠0 := by exact_mod_cast hm0.ne'
  have hs : uniformFaceMass (forestLiftTopFlat F m R) S≠0 := by
    intro h0
    rw [hBottom,h0,zero_div] at hy
    exact (lt_irrefl _ hy)
  unfold pathMean forestLiftUp uniformFaceMoment
  rw [dite_eq_left hy,forest_flat_face_num,sum_div]
  apply sum_congr rfl
  intro x _
  change ((R.mass x*(D x).mass y)/(forestLiftBottomMass R D y))*f (forestLiftTopLabels x)=_
  rw [hq,hBottom]
  change _=(if S⊆forestLiftTopLabels x then R.mass x*f (forestLiftTopLabels x) else 0)/uniformFaceMass (forestLiftTopFlat F m R) S
  split_ifs <;> field_simp [hm,hs]; simp

end
end JSP960.CriticalQuery.Predictable

