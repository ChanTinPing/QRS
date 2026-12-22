module

public import CriticalQueryTrueResidualForestChordPathPhysical
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset
noncomputable section
variable {X : Type*} [DecidableEq X]

theorem forest_mark_prob_sibling (H : Finset X) (G : SimpleGraph X) (c s : ForestShape)
    (p : Option X) (i : ForestPosition s) (y : X)
    (hp : 0<(forestLabelings H G (.cons c s) p).card) :
    forestMarkProb H G (.cons c s) p (.inr (.inr i)) y =
      forestMarkProb H G s p i y := by
  let S : ℕ := ∑ x∈forestAllowed H G p,(forestLabelings H G c (some x)).card
  have ht : (forestLabelings H G (.cons c s) p).card = S*(forestLabelings H G s p).card := by
    rw [forest_labelings_card_rec,sum_mul]
  have hS : S≠0 := fun hs=>by simp [ht,hs] at hp
  unfold forestMarkProb
  rw [forest_mark_count_sibling,ht,Nat.cast_mul,Nat.cast_mul]
  exact mul_div_mul_left _ _ (by exact_mod_cast hS)

def forestMarkSteps : (t : ForestShape)→ForestPosition t→List ForestShape
  | .nil, x => nomatch x
  | .cons c _, .inl _ => [c]
  | .cons c _, .inr (.inl j) => c::forestMarkSteps c j
  | .cons _ s, .inr (.inr j) => forestMarkSteps s j

theorem forest_mark_steps_length (t : ForestShape) (i : ForestPosition t) :
    (forestMarkSteps t i).length=forestPosDepth t i+1 := by
  induction t with
  | nil => exact nomatch i
  | cons c s hc hs =>
    rcases i with u|(i|i)
    · rfl
    · exact congrArg (·+1) (hc i)
    · exact hs i

def forestRawMarkRow (H : Finset X) (G : SimpleGraph X) (c : ForestShape)
    (p : Option X) (y : X) : ℝ :=
  if y∈forestAllowed H G p then
    ((forestLabelings H G c (some y)).card:ℝ)/
      (∑ x∈forestAllowed H G p,((forestLabelings H G c (some x)).card:ℝ))
  else 0

def forestRawMarkEval (H : Finset X) (G : SimpleGraph X)
    (p : Option X) (y : X) : List ForestShape→ℝ
  | [] => 0
  | [c] => forestRawMarkRow H G c p y
  | c::(d::r) => ∑ x∈forestAllowed H G p, forestRawMarkRow H G c p x *
      forestRawMarkEval H G (some x) y (d::r)
termination_by t=>t.length

omit [DecidableEq X] in
theorem forest_labelings_pos_of_allowed (H : Finset X) (G : SimpleGraph X)
    (hH : ∀ x∈H, (forestAllowed H G (some x)).Nonempty)
    (t : ForestShape) (p : Option X) (hp : (forestAllowed H G p).Nonempty) :
    0<(forestLabelings H G t p).card := by
  classical
  induction t generalizing p with
  | nil => exact card_pos.mpr ⟨PUnit.unit,Finset.mem_singleton_self _⟩
  | cons c s hc hs =>
    rw [forest_labelings_card_rec]
    obtain ⟨x,hx⟩ := hp
    have hX : x∈H := (mem_filter.mp hx).1
    exact (Nat.mul_pos (hc (some x) (hH x hX)) (hs p ⟨x,hx⟩)).trans_le
      (single_le_sum (f:=fun x=>(forestLabelings H G c (some x)).card*(forestLabelings H G s p).card)
        (fun _ _=>Nat.zero_le _) hx)

theorem forest_mark_actual_path (H : Finset X) (G : SimpleGraph X)
    (hH : ∀ x∈H, (forestAllowed H G (some x)).Nonempty)
    (t : ForestShape) (p : Option X) (i : ForestPosition t) (y : X)
    (hp : (forestAllowed H G p).Nonempty) :
    forestMarkProb H G t p i y = forestRawMarkEval H G p y (forestMarkSteps t i) := by
  classical
  induction t generalizing p with
  | nil => exact nomatch i
  | cons c s hc hs =>
    have hpos := forest_labelings_pos_of_allowed H G hH (.cons c s) p hp
    rcases i with u|(i|i)
    · unfold forestMarkProb forestMarkCount
      rw [show forestMarkSteps (.cons c s) (.inl u) = [c] from rfl,forestRawMarkEval]
      change (((forestLabelings H G (.cons c s) p).filter (fun a=>forestLabelRoot a=y)).card:ℝ) /
          ((forestLabelings H G (.cons c s) p).card:ℝ) = forestRawMarkRow H G c p y
      rw [forest_labelings_root_fiber_probability H G c s p y hpos]
      unfold forestRawMarkRow
      simp only [forest_labelings_card_eq_host]
    · rw [forest_mark_prob_child H G c s p i y hpos]
      have hlist : forestMarkSteps c i ≠ [] := by
        intro h
        have hh := forest_mark_steps_length c i
        rw [h,List.length_nil] at hh
        omega
      change _=forestRawMarkEval H G p y (c::forestMarkSteps c i)
      generalize hstep : forestMarkSteps c i = l at hlist ⊢
      cases l with
      | nil => exact False.elim (hlist rfl)
      | cons d r =>
        rw [forestRawMarkEval]
        apply sum_congr rfl
        intro x hx
        rw [hc (some x) i (hH x (mem_filter.mp hx).1),hstep]
        unfold forestRawMarkRow
        rw [ite_eq_left hx]
    · exact (forest_mark_prob_sibling H G c s p i y hpos).trans (hs p i hp)

end
end JSP960.CriticalQuery.FixedSample
