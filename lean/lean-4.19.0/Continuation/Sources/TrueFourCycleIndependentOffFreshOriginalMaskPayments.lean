module

public import TrueFourCycleIndependentOffFreshBridgeMasksFinite
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Matrix
open scoped Classical BigOperators Matrix
noncomputable section

/-- Any actual path predicate keeps one weight h^-m per retained
walk. This permits both counting masks to be fed into the same
finite endpoint cardinality ledger. -/
theorem off_fresh_actual_link_mask_card_weight {I : Type*} [Fintype I] [DecidableEq I]
    (A : I→I→Prop) (h : ℝ) (m : ℕ) (x y : I)
    (P : OffFreshWalkCode I m→Prop) [DecidablePred P] :
    (((offFreshWalkClosedRoster A m x y).filter P).card:ℝ)*(h⁻¹)^m =
      ∑ w : OffFreshWalkCode I m,
        if P w then offFreshWalkClosedWeight (offFreshNormalizedLink A h) m x w y else 0 := by
  let g := (h⁻¹)^m
  have hW (w : OffFreshWalkCode I m) :
      (if P w then offFreshWalkClosedWeight (offFreshNormalizedLink A h) m x w y else 0)=
        if w∈(offFreshWalkClosedRoster A m x y).filter P then g else 0 := by
    rw [off_fresh_binary_native_walk_weight]
    by_cases hp : P w <;> by_cases hl : offFreshWalkClosedOK A m x w y <;>
      simp [hp,hl,g,offFreshWalkClosedRoster]
  simp_rw [hW,←Finset.sum_filter]
  have hf : Finset.univ.filter (fun w => w ∈ (offFreshWalkClosedRoster A m x y).filter P) =
      (offFreshWalkClosedRoster A m x y).filter P := by ext w; simp
  rw [hf]
  simp [g,nsmul_eq_mul]

theorem off_fresh_actual_named_mask_weight_le {I : Type*} [Fintype I] [DecidableEq I]
    (A : I→I→Prop) (h : ℝ) (x y z : I) (a b R s : ℕ) (U V : ℝ)
    (ha : 0<a) (hb : 0<b) (hTot : 2*s≤a+b) (hMax : a+b≤R)
    (hU : 0≤U) (hV : 0≤V) :
    let K := offFreshNormalizedLink A h
    (∀ t x y,0≤(K^t) x y) →
    (∀ t,0<t → t≤R → ∀ x y,(K^t) x y≤U) →
    (∀ t,s≤t → t≤R → ∀ x y,(K^t) x y≤V) →
    (((offFreshWalkClosedRoster A (b+a) x y).filter
      (fun w=>offFreshWalkTapeLast a x (offFreshTakeWalkCode a b w)=z)).card:ℝ)*(h⁻¹)^(b+a)≤U*V := by
  intro K hP hShort hLong
  rw [off_fresh_actual_link_mask_card_weight A h (b+a) x y
    (fun w=>offFreshWalkTapeLast a x (offFreshTakeWalkCode a b w)=z),
    off_fresh_actual_tape_named_mask_exact]
  exact off_fresh_bridge_forbidden_label_bill_finite (fun t=>K^t) s a b R x z y U V
    ha hb hTot hMax hU hV hP hShort hLong

theorem off_fresh_actual_repeat_mask_weight_le {I : Type*} [Fintype I] [DecidableEq I]
    (A : I→I→Prop) (h : ℝ) (x y : I) (a d b R s : ℕ) (U V : ℝ)
    (hd : 0<d) (hOuter : 0<a+b) (hTot : 2*s≤a+d+b) (hMax : a+d+b≤R)
    (hU : 0≤U) (hV : 0≤V) :
    let K := offFreshNormalizedLink A h
    let Z (w : OffFreshWalkCode I (b+d+a)) :=
      offFreshWalkTapeLast a x (offFreshTakeWalkCode a (b+d) w)
    let Mid (w : OffFreshWalkCode I (b+d+a)) :=
      offFreshTakeWalkCode d b (offFreshDropWalkCode a (b+d) w)
    (∀ t x y,0≤(K^t) x y) →
    (∀ t,0<t → t≤R → ∀ x y,(K^t) x y≤U) →
    (∀ t,s≤t → t≤R → ∀ x y,(K^t) x y≤V) →
    (((offFreshWalkClosedRoster A (b+d+a) x y).filter
      (fun w=>offFreshWalkTapeLast d (Z w) (Mid w)=Z w)).card:ℝ)*(h⁻¹)^(b+d+a)≤U*V := by
  intro K Z Mid hP hShort hLong
  rw [off_fresh_actual_link_mask_card_weight A h (b+d+a) x y
    (fun w=>offFreshWalkTapeLast d (Z w) (Mid w)=Z w),
    off_fresh_actual_tape_repeat_mask_exact]
  have hComp : (∑ z,(K^a) x z*(K^b) z y)=(K^(a+b)) x y := by rw [pow_add,Matrix.mul_apply]
  exact off_fresh_bridge_collision_bill_finite (fun t=>K^t) s a d b R x y U V
    hd hOuter hTot hMax hU hV hP hShort hLong hComp

#print axioms off_fresh_actual_named_mask_weight_le
#print axioms off_fresh_actual_repeat_mask_weight_le
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
