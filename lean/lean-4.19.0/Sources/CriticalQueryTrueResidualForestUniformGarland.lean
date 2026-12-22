module

public import CriticalQueryTrueResidualForestUniformTripleMarginal
@[expose] public section
namespace JSP960.CriticalQuery.Predictable
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def uniformFaceNegative (q : FiniteLaw (Finset V)) (m : ℕ) (S : Finset V) : Prop :=
  ∀ g : UniformFaceSites q S→ℝ,
    (∑ x,uniformFaceStepMass q m S x*g x*forestLinkApply (uniformFacePairStep q m S) g x)≤
      (forestLinkMean (uniformFaceStepMass q m S) g)^2

def uniformFaceLinkConnected (q : FiniteLaw (Finset V)) (m : ℕ) (S : Finset V) : Prop :=
  ∀ x y : UniformFaceSites q S,x=y ∨ 0<uniformFacePairStep q m S x y ∨
    ∃ z,0<uniformFacePairStep q m S x z ∧ 0<uniformFacePairStep q m S z y

theorem uniform_face_garland_one_step (q : FiniteLaw (Finset V)) (m : ℕ)
    (hr : ∀ T,0<q.mass T→T.card=m) (S : Finset V)
    (hm : S.card+2<m) (hS : 0<uniformFaceMass q S)
    (hConn : uniformFaceLinkConnected q m S)
    (hNext : ∀ x : UniformFaceSites q S,uniformFaceNegative q m (insert x.val S)) :
    uniformFaceNegative q m S := by
  classical
  intro g
  let p := uniformFaceStepMass q m S
  let P := uniformFacePairStep q m S
  have h2 : S.card+1<m := by omega
  apply forest_link_garland_descent p P (uniform_face_step_mass_pos q m S (by omega) hS)
    (uniform_face_step_mass_total q m hr S (by omega) hS) (uniform_face_pair_step_nonneg q m S)
    (uniform_face_pair_rows q m hr S h2) (uniform_face_pair_reversible q m S h2 hS) hConn
  intro f
  apply forest_garland_triple_squared_bound _ (uniform_face_triple_cycle q m S hm hS) p P
    (uniform_face_triple_pair_marginal q m hr S hm) f
  intro x
  rw [uniform_face_link_triple_conditional,uniform_face_link_apply_lower_mean]
  apply mul_le_mul_of_nonneg_left _ (uniform_face_step_mass_pos q m S (by omega) hS x).le
  have h := hNext x (f∘uniformFaceUpperSite q S x)
  unfold forestLinkApply at h
  simp only [Function.comp_apply,mul_sum] at h
  simpa only [mul_assoc,mul_left_comm,mul_comm] using h

theorem uniform_face_garland_from_codim_two (q : FiniteLaw (Finset V)) (m : ℕ)
    (hr : ∀ T,0<q.mass T→T.card=m)
    (hBase : ∀ S : Finset V,S.card+2=m→0<uniformFaceMass q S→uniformFaceNegative q m S)
    (hConn : ∀ S : Finset V,S.card+2<m→0<uniformFaceMass q S→uniformFaceLinkConnected q m S)
    (S : Finset V) (hm : S.card+2≤m) (hS : 0<uniformFaceMass q S) :
    uniformFaceNegative q m S := by
  have h (k : ℕ) (R : Finset V) (hK : m-R.card=k) (hmR : R.card+2≤m)
      (hR : 0<uniformFaceMass q R) : uniformFaceNegative q m R := by
    induction k using Nat.strong_induction_on generalizing R with
    | ind k ih =>
      by_cases he : R.card+2=m
      · exact hBase R he hR
      have hlt : R.card+2<m := by omega
      apply uniform_face_garland_one_step q m hr R hlt hR (hConn R hlt hR)
      intro x
      have hx := (uniform_face_link_support_mem q R _).mp x.property
      have hCard : (insert x.val R).card=R.card+1 := card_insert_of_notMem hx.1
      exact ih (m-(R.card+1)) (by omega) (insert x.val R) (by rw [hCard])
        (by rw [hCard]; omega) hx.2
  exact h _ S rfl hm hS
end
end JSP960.CriticalQuery.Predictable
