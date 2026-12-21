module

public import TrueFourCycleIndependentOffFreshActualSimpleRoster
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Matrix
open scoped Classical BigOperators Matrix
noncomputable section

theorem off_fresh_native_vertex_ban_payment {I : Type*} [Fintype I] [DecidableEq I]
    (A : I→I→Prop) (h : ℝ) (x y z : I) (m a b R s : ℕ) (U V : ℝ)
    (hLen : b+a=m) (ha : 0<a) (hb : 0<b) (hTot : 2*s≤a+b) (hMax : a+b≤R)
    (hU : 0≤U) (hV : 0≤V) :
    let K := offFreshNormalizedLink A h
    (∀ t x y,0≤(K^t) x y) →
    (∀ t,0<t → t≤R → ∀ x y,(K^t) x y≤U) →
    (∀ t,s≤t → t≤R → ∀ x y,(K^t) x y≤V) →
    (((offFreshWalkClosedRoster A m x y).filter
      (fun w=>offFreshWalkVertex m x w ⟨a,by omega⟩=z)).card:ℝ)*(h⁻¹)^m≤U*V := by
  subst m
  intro K hP hShort hLong
  simp_rw [off_fresh_walk_vertex_at_cut a b x]
  exact off_fresh_actual_named_mask_weight_le A h x y z a b R s U V
    ha hb hTot hMax hU hV hP hShort hLong

theorem off_fresh_native_vertex_repeat_payment {I : Type*} [Fintype I] [DecidableEq I]
    (A : I→I→Prop) (h : ℝ) (x y : I) (m a d b R s : ℕ) (U V : ℝ)
    (hLen : b+d+a=m) (hd : 0<d) (hOuter : 0<a+b)
    (hTot : 2*s≤a+d+b) (hMax : a+d+b≤R) (hU : 0≤U) (hV : 0≤V) :
    let K := offFreshNormalizedLink A h
    (∀ t x y,0≤(K^t) x y) →
    (∀ t,0<t → t≤R → ∀ x y,(K^t) x y≤U) →
    (∀ t,s≤t → t≤R → ∀ x y,(K^t) x y≤V) →
    (((offFreshWalkClosedRoster A m x y).filter
      (fun w=>offFreshWalkVertex m x w ⟨a+d,by omega⟩=
        offFreshWalkVertex m x w ⟨a,by omega⟩)).card:ℝ)*(h⁻¹)^m≤U*V := by
  subst m
  intro K hP hShort hLong
  simp_rw [←off_fresh_walk_repeat_iff_native_vertices a d b x]
  exact off_fresh_actual_repeat_mask_weight_le A h x y a d b R s U V
    hd hOuter hTot hMax hU hV hP hShort hLong

#print axioms off_fresh_native_vertex_ban_payment
#print axioms off_fresh_native_vertex_repeat_payment
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
