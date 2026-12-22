module

public import BookPrivateCavitySameMStaticTrueDegreeMatchingDiscrepancy
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.CodegreeMomentAssembly JSP960.BookSingleSurvival.PrefixMixture
open scoped BigOperators
variable {V : Type*} [DecidableEq V]

theorem linkMatch_append (S : Finset V) (q r : List (V×V)) :
    linkMatch S (q++r)=linkMatch (linkMatch S q) r := by
  induction q generalizing S with
  | nil => rfl
  | cons e q ih =>
    exact ih (linkMatchStep S e)

theorem linkMatch_insert_bound (S : Finset V) (e : V×V) (q r : List (V×V))
    (hr : ∀ z∈r,z.1≠z.2) :
    |((linkMatch S (q++e::r)).card:ℝ)-((linkMatch S (q++r)).card:ℝ)|≤2 := by
  rw [linkMatch_append,linkMatch_append]
  change |((linkMatch (linkMatchStep (linkMatch S q) e) r).card:ℝ)-
    ((linkMatch (linkMatch S q) r).card:ℝ)|≤2
  by_cases he : e.1∈linkMatch S q ∧ e.2∈linkMatch S q
  · rw [linkMatchStep,ite_eq_left he,abs_sub_comm]
    exact linkMatch_two_tip_card _ _ _ _ hr
  · simp [linkMatchStep,he]

theorem linkMatch_move_mark_bound (S : Finset V) (e : V×V)
    (p q r : List (V×V)) (hr : ∀ z∈q++r,z.1≠z.2) :
    |((linkMatch S (p++e::(q++r))).card:ℝ)-((linkMatch S ((p++q)++e::r)).card:ℝ)|≤4 := by
  have h := linkMatch_insert_bound S e p (q++r) hr
  have hh := linkMatch_insert_bound S e (p++q) r (fun z hz=>hr z (List.mem_append_right _ hz))
  rw [List.append_assoc,abs_sub_comm
    ((linkMatch S (p++(q++e::r))).card:ℝ)] at hh
  let a : ℝ := (linkMatch S (p++e::(q++r))).card
  let b : ℝ := (linkMatch S (p++(q++r))).card
  let c : ℝ := (linkMatch S ((p++q)++e::r)).card
  change |a-c|≤4
  rw [show a-c=(a-b)+(b-c) by ring]
  have hh' : |b-c|≤2 := by simpa only [b,c,List.append_assoc] using hh
  exact (abs_add_le _ _).trans (by linarith only [h,hh'])

noncomputable def suffixMatchingValue {X : Type*} (P : OutcomeLaw X)
    (r : X→List (V×V)) (S : Finset V) : ℝ :=
  mean P (fun x=>(linkMatch S (r x)).card)

theorem expected_matching_diff_bound {X : Type*} (P : OutcomeLaw X)
    (r : X→List (V×V)) (S T : Finset V) {B : ℝ}
    (h : ∀ x∈P.outcomes,|((linkMatch S (r x)).card:ℝ)-((linkMatch T (r x)).card:ℝ)|≤B) :
    |suffixMatchingValue P r S-suffixMatchingValue P r T|≤B := by
  unfold suffixMatchingValue mean
  rw [←sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ x∈P.outcomes,P.weight x*B := by
      apply sum_le_sum
      intro x hx
      rw [←mul_sub,abs_mul,abs_of_nonneg (P.weight_nonneg x hx)]
      exact mul_le_mul_of_nonneg_left (h x hx) (P.weight_nonneg x hx)
    _ = _ := by rw [←sum_mul,P.total,one_mul]

theorem expected_matching_one_tip {X : Type*} (P : OutcomeLaw X)
    (r : X→List (V×V)) (S : Finset V) (v : V)
    (hr : ∀ x∈P.outcomes,∀ e∈r x,e.1≠e.2) :
    |suffixMatchingValue P r S-suffixMatchingValue P r (S.erase v)|≤1 :=
  expected_matching_diff_bound P r S (S.erase v)
    (fun x hx=>linkMatch_one_tip_card S v (r x) (hr x hx))

theorem expected_matching_two_tip_interaction {X : Type*} (P : OutcomeLaw X)
    (r : X→List (V×V)) (S : Finset V) (u v : V)
    (hr : ∀ x∈P.outcomes,∀ e∈r x,e.1≠e.2) :
    |suffixMatchingValue P r ((S.erase u).erase v)-suffixMatchingValue P r S +
      (suffixMatchingValue P r S-suffixMatchingValue P r (S.erase u))+
      (suffixMatchingValue P r S-suffixMatchingValue P r (S.erase v))|≤2 := by
  let F := suffixMatchingValue P r
  have hS := expected_matching_one_tip P r S v hr
  have hU := expected_matching_one_tip P r (S.erase u) v hr
  change |F ((S.erase u).erase v)-F S+(F S-F (S.erase u))+(F S-F (S.erase v))|≤_
  rw [show F ((S.erase u).erase v)-F S+(F S-F (S.erase u))+(F S-F (S.erase v))=
    (F ((S.erase u).erase v)-F (S.erase u))+(F S-F (S.erase v)) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_sub_comm (F ((S.erase u).erase v))]
  linarith only [hS,hU]

end JSP960.BookPrivateCavity.SameM.DegreeEnergy
