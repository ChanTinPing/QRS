module

public import BookPrivateCavitySameMColorRowsParity
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open scoped BigOperators

variable {V I : Type*} [Fintype V] [Fintype I] [DecidableEq I]

def crossTerms (comp : V→I) : Finset (V×V) :=
  Finset.univ.filter (fun xy => comp xy.1 ≠ comp xy.2)

def crossComponent (comp : V→I) (xy : V×V) : Finset I := {comp xy.1,comp xy.2}

def crossRoster (comp : V→I) : Finset (Finset I) :=
  (crossTerms comp).image (crossComponent comp)

noncomputable def crossCoeff (comp : V→I) (W : V×V→ℝ) (S : Finset I) : ℝ :=
  ∑ xy ∈ (crossTerms comp).filter (fun xy => crossComponent comp xy=S), W xy

omit [Fintype I] in
theorem crossRoster_card_two (comp : V→I) (S : Finset I) (h : S∈crossRoster comp) : S.card=2 := by
  unfold crossRoster at h
  obtain ⟨xy,hxy,rfl⟩ := Finset.mem_image.mp h
  have hne : comp xy.1≠comp xy.2 := (Finset.mem_filter.mp hxy).2
  simp [crossComponent,hne]

omit [Fintype I] in
theorem cross_group_eq_score (comp : V→I) (W : V×V→ℝ) (s : I→Bool) :
    (∑ xy∈crossTerms comp,W xy*boolSign (s (comp xy.1))*boolSign (s (comp xy.2))) =
      colorScore (crossRoster comp) (crossCoeff comp W) s := by
  have hp : ∀ xy∈crossTerms comp,
      W xy*boolSign (s (comp xy.1))*boolSign (s (comp xy.2)) =
        W xy*colorChar (crossComponent comp xy) s := by
    intro xy hxy
    have hne : comp xy.1 ≠ comp xy.2 := (Finset.mem_filter.mp hxy).2
    simp [crossComponent,colorChar,Finset.prod_insert,hne,mul_assoc]
  rw [Finset.sum_congr rfl hp]
  unfold colorScore crossCoeff crossRoster
  rw [←Finset.sum_fiberwise_of_maps_to (g:=crossComponent comp)
    (fun x hx => Finset.mem_image_of_mem (crossComponent comp) hx)]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun xy hxy => by rw [(Finset.mem_filter.mp hxy).2]

theorem crossParity_tail (comp : V→I) (W : V×V→ℝ) (O : Finset I) (b : Bool)
    (hO : 5≤O.card) (r : ℝ) (hr : 0<r) :
    (((parityColorings O b).filter fun s => r ≤ |(∑ xy∈crossTerms comp,W xy*boolSign (s (comp xy.1))*boolSign (s (comp xy.2)))|).card : ℝ) /
       ((parityColorings O b).card : ℝ) ≤
         (∑ S∈crossRoster comp,(crossCoeff comp W S)^2)/r^2 := by
  simp_rw [cross_group_eq_score]
  exact colorScore_parity_tail O b _ _ hO
    (fun S h => (crossRoster_card_two comp S h).le) r hr

end JSP960.BookPrivateCavity.SameM
