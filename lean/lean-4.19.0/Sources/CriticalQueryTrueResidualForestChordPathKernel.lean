module

public import CriticalQueryTrueResidualForestChordPathCount
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset
noncomputable section
variable {X : Type*} [DecidableEq X]

def forestMarkCount (H : Finset X) (G : SimpleGraph X) (t : ForestShape)
    (p : Option X) (i : ForestPosition t) (y : X) : ℕ :=
  ((forestLabelings H G t p).filter (fun a=>forestPosLabel t a i=y)).card

def forestMarkProb (H : Finset X) (G : SimpleGraph X) (t : ForestShape)
    (p : Option X) (i : ForestPosition t) (y : X) : ℝ :=
  (forestMarkCount H G t p i y:ℝ)/((forestLabelings H G t p).card:ℝ)

theorem forest_mark_count_child (H : Finset X) (G : SimpleGraph X) (c s : ForestShape)
    (p : Option X) (i : ForestPosition c) (y : X) :
    forestMarkCount H G (.cons c s) p (.inr (.inl i)) y =
      (∑ x∈forestAllowed H G p,forestMarkCount H G c (some x) i y)*
        (forestLabelings H G s p).card := by
  classical
  unfold forestMarkCount
  have Hrec := forest_labelings_filtered_card_rec H G c s p
    (fun _ b=>forestPosLabel c b i=y) (fun _ _=>True)
  rw [sum_mul]
  simpa [forestPosLabel] using! Hrec

theorem forest_mark_count_sibling (H : Finset X) (G : SimpleGraph X) (c s : ForestShape)
    (p : Option X) (i : ForestPosition s) (y : X) :
    forestMarkCount H G (.cons c s) p (.inr (.inr i)) y =
      (∑ x∈forestAllowed H G p,(forestLabelings H G c (some x)).card)*
        forestMarkCount H G s p i y := by
  classical
  unfold forestMarkCount
  have Hrec := forest_labelings_filtered_card_rec H G c s p
    (fun _ _=>True) (fun _ b=>forestPosLabel s b i=y)
  rw [sum_mul]
  simpa [forestPosLabel] using! Hrec

/-- Each path step uses the true root incidence kernel; its unchosen
branches cancel. A zero-support child contributes zero exactly. -/
theorem forest_mark_prob_child (H : Finset X) (G : SimpleGraph X) (c s : ForestShape)
    (p : Option X) (i : ForestPosition c) (y : X)
    (hp : 0<(forestLabelings H G (.cons c s) p).card) :
    forestMarkProb H G (.cons c s) p (.inr (.inl i)) y =
      ∑ x∈forestAllowed H G p,
        (((forestLabelings H G c (some x)).card:ℝ) /
          (∑ z∈forestAllowed H G p,((forestLabelings H G c (some z)).card:ℝ))) *
          forestMarkProb H G c (some x) i y := by
  let K := fun x=>((forestLabelings H G c (some x)).card:ℝ)
  let S : ℝ := ∑ x∈forestAllowed H G p,K x
  let R : ℝ := (forestLabelings H G s p).card
  have htotal : ((forestLabelings H G (.cons c s) p).card:ℝ) = S*R := by
    rw [forest_labelings_card_rec,sum_mul,Nat.cast_sum]
    exact sum_congr rfl (fun x _=>Nat.cast_mul _ _)
  have hp' : 0<((forestLabelings H G (.cons c s) p).card:ℝ) := by exact_mod_cast hp
  rw [htotal] at hp'
  have hR : R≠0 := fun h=>by simp [h] at hp'
  unfold forestMarkProb
  rw [forest_mark_count_child,htotal,Nat.cast_mul,Nat.cast_sum,mul_div_mul_right _ _ hR,sum_div]
  apply sum_congr rfl
  intro x hx
  change (forestMarkCount H G c (some x) i y:ℝ)/S =
    (K x/S)*((forestMarkCount H G c (some x) i y:ℝ)/K x)
  by_cases hk : K x=0
  · have hb : (forestLabelings H G c (some x)).card=0 := by dsimp [K] at hk; exact_mod_cast hk
    have hm : forestMarkCount H G c (some x) i y=0 :=
      Nat.eq_zero_of_le_zero ((card_filter_le _ _).trans (le_of_eq hb))
    simp [hm,hk]
  · have hm : K x/S/K x=1/S := by
      rw [div_right_comm,div_self hk]
    rw [←mul_div_assoc, mul_comm (K x / S), mul_div_assoc, hm, mul_one_div]

end
end JSP960.CriticalQuery.FixedSample
