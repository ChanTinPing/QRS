module

public import CriticalQueryTrueResidualForestRankTwoChart
public import CriticalQueryTrueResidualForestWeightedIso
@[expose] public section
namespace JSP960.CriticalQuery.Predictable
open Finset
open scoped Classical
noncomputable section
variable {E : Type*} [Fintype E] [DecidableEq E]

def forestCondTop (F : Finset E→Prop) (hF : F ∅)
    (m : ℕ) (hm : Fintype.card E≤m) (p : ℝ) (hp : 0<p) (hp1 : p<1) :
    FiniteLaw (Finset (E⊕Fin m)) :=
  forestLiftTopFlat F m (forestPolarizedLift F m hm (edgeProductConditionedLaw F hF p hp hp1))

theorem forest_rank_two_pair_exact_raw
    (F : Finset E→Prop) (hF : F ∅) (m : ℕ) (hm : Fintype.card E≤m)
    (p : ℝ) (hp : 0<p) (hp1 : p<1) (S : Finset (E⊕Fin m))
    (hRank : S.card+2=m)
    (hS : 0<uniformFaceMass (forestCondTop F hF m hm p hp hp1) S)
    (x y : UniformFaceSites (forestCondTop F hF m hm p hp hp1) S) :
    let Q := forestCondTop F hF m hm p hp hp1
    let T := insert y.val (insert x.val S)
    let u := p/(1-p)
    let a := 1/(2*uniformFaceMass Q S*edgeLawNorm F u)
    uniformFaceStepMass Q m S x*uniformFacePairStep Q m S x y =
      a*(if x≠y ∧ F T.toLeft then forestPolarizedCoefficient m T.toLeft.card u else 0) := by
  classical
  let q := edgeProductConditionedLaw F hF p hp hp1
  let Q := forestCondTop F hF m hm p hp hp1
  let T := insert y.val (insert x.val S)
  let u := p/(1-p)
  let a := 1/(2*uniformFaceMass Q S*edgeLawNorm F u)
  change uniformFaceStepMass Q m S x*uniformFacePairStep Q m S x y =
    a*(if x≠y ∧ F T.toLeft then forestPolarizedCoefficient m T.toLeft.card u else 0)
  rw [uniform_face_pair_joint_exact Q m S (by omega) hS]
  by_cases he : x=y
  · simp [he]
  have hx := ((uniform_face_link_support_mem Q S _).mp x.property).1
  have hy := ((uniform_face_link_support_mem Q S _).mp y.property).1
  have hD : y.val≠x.val := fun h=>he (Subtype.ext h.symm)
  have hC : T.card=m := by
    unfold T
    rw [card_insert_of_notMem (by simp [hD,hy]),card_insert_of_notMem hx,hRank]
  have hqt : uniformFaceMass Q T=Q.mass T :=
    uniform_face_mass_at_top Q m (forest_lift_top_flat_supported_rank F m _) T hC
  have hRaw := forest_lift_flat_top_exact_if F m hm q T hC
  change Q.mass T=_ at hRaw
  have hN : m-S.card=2 := by omega
  have hN' : m-(S.card+1)=1 := by omega
  change (if x=y then 0 else uniformFaceMass Q T /
    ((↑(m-S.card:ℕ)*↑(m-(S.card+1):ℕ):ℝ)*uniformFaceMass Q S))=_
  rw [ite_eq_right he,hqt,hRaw,hN,hN']
  by_cases hT : F T.toLeft
  · simp only [dite_eq_left hT,ite_eq_left (show x≠y ∧ F T.toLeft from ⟨he,hT⟩),Nat.cast_ofNat,Nat.cast_one,mul_one]
    have hQ : q.mass (⟨T.toLeft,hT⟩ : FeasibleEdgeState E F)=u^T.toLeft.card/edgeLawNorm F u := rfl
    rw [hQ]
    unfold a forestPolarizedCoefficient
    ring
  · simp [hT]

end
end JSP960.CriticalQuery.Predictable
