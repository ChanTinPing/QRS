module

public import TrueFourCycleIndependentOffFreshActualWalkJoinEquiv
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Matrix
open scoped Classical BigOperators Matrix
noncomputable section

/-- Original unpartitioned tape with its t-th vertex fixed to z. -/
theorem off_fresh_actual_tape_named_mask_exact {I : Type*} [Fintype I] [DecidableEq I]
    (K : Matrix I I ℝ) (x z y : I) (t s : ℕ) :
    (∑ w : OffFreshWalkCode I (s+t),
      if offFreshWalkTapeLast t x (offFreshTakeWalkCode t s w)=z then
        offFreshWalkClosedWeight K (s+t) x w y else 0)=
      (K^t) x z*(K^s) z y := by
  let E := offFreshActualWalkJoinEquiv I t s
  let f (w : OffFreshWalkCode I (s+t)) :=
    if offFreshWalkTapeLast t x (offFreshTakeWalkCode t s w)=z then
      offFreshWalkClosedWeight K (s+t) x w y else 0
  change (∑ w,f w)=_
  rw [←E.sum_comp f,Fintype.sum_prod_type]
  simp only [f,E,offFreshActualWalkJoinEquiv,Equiv.coe_fn_mk,off_fresh_take_join_walk]
  exact off_fresh_walk_named_hit_exact K x z y t s

/-- Original unpartitioned tape with its vertices at cuts a and
a+d constrained to agree. The intermediate label is summed once,
without imposing an additional endpoint condition elsewhere. -/
theorem off_fresh_actual_tape_repeat_mask_exact {I : Type*} [Fintype I] [DecidableEq I]
    (K : Matrix I I ℝ) (x y : I) (a d b : ℕ) :
    let Z (w : OffFreshWalkCode I (b+d+a)) :=
      offFreshWalkTapeLast a x (offFreshTakeWalkCode a (b+d) w)
    let Mid (w : OffFreshWalkCode I (b+d+a)) :=
      offFreshTakeWalkCode d b (offFreshDropWalkCode a (b+d) w)
    (∑ w : OffFreshWalkCode I (b+d+a),
      if offFreshWalkTapeLast d (Z w) (Mid w)=Z w then
        offFreshWalkClosedWeight K (b+d+a) x w y else 0)=
      ∑ z,(K^a) x z*(K^d) z z*(K^b) z y := by
  intro Z Mid
  let f (z : I) (w : OffFreshWalkCode I (b+d+a)) :=
    if Z w=z ∧ offFreshWalkTapeLast d z (Mid w)=z then
      offFreshWalkClosedWeight K (b+d+a) x w y else 0
  have hSum (w : OffFreshWalkCode I (b+d+a)) :
      (∑ z,f z w) =
        if offFreshWalkTapeLast d (Z w) (Mid w)=Z w then
          offFreshWalkClosedWeight K (b+d+a) x w y else 0 := by
    rw [Finset.sum_eq_single (Z w)]
    · simp [f]
    · intro z _ hz
      simp [f,Ne.symm hz]
    · simp
  simp_rw [←hSum]
  rw [Finset.sum_comm]
  let E := ((Equiv.refl (OffFreshWalkCode I a)).prodCongr (offFreshActualWalkJoinEquiv I d b)).trans
    (offFreshActualWalkJoinEquiv I a (b+d))
  simp_rw [←E.sum_comp (fun w=>f _ w), Fintype.sum_prod_type]
  simp only [f,Z,Mid,E,Equiv.trans_apply,Equiv.prodCongr_apply,Prod.map_fst,Prod.map_snd,Equiv.refl_apply,
    offFreshActualWalkJoinEquiv,Equiv.coe_fn_mk,off_fresh_take_join_walk,off_fresh_drop_join_walk]
  exact off_fresh_walk_repeated_hit_exact K x y a d b

#print axioms off_fresh_actual_tape_named_mask_exact
#print axioms off_fresh_actual_tape_repeat_mask_exact
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
