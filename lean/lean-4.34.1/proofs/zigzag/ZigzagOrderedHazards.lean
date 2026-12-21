module

public import ZigzagConditionalTagBound
@[expose] public section

/-! Exact ordered factorization of the tagged avoidance probability. -/
open Finset
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

variable {X I : Type} [DecidableEq X] [LinearOrder I]

def cubePredecessors (T : Finset I) (i : I) : Finset I := T.filter (· < i)

def cubeHazard (B : Finset X) (odds : X → ℝ) (support : I → Finset X) (T : Finset I) (i : I) : ℝ :=
  oddsProbability B odds (fun S => support i ⊆ S ∧ cubeAvoid support (cubePredecessors T i) S)/
    oddsProbability B odds (cubeAvoid support (cubePredecessors T i))

omit [DecidableEq X] [LinearOrder I] in
theorem oddsProbability_avoid_positive (B : Finset X) (odds : X → ℝ) (nn : ∀ x, 0 ≤ odds x)
    (support : I → Finset X) (T : Finset I) (h : ∀ i ∈ T, (support i).Nonempty) :
    0 < oddsProbability B odds (cubeAvoid support T) := by
  have empty : cubeAvoid support T ∅ := by
    intro i hi sub
    obtain ⟨x,hx⟩ := h i hi
    exact notMem_empty x (sub hx)
  have a : (1:ℝ) ≤ oddsSum B odds (fun S => if cubeAvoid support T S then 1 else 0) := by
    unfold oddsSum
    have h := single_le_sum (f:=fun S => (∏ x ∈ S, odds x)*(if cubeAvoid support T S then (1:ℝ) else 0))
      (fun S _ => mul_nonneg (prod_nonneg fun x _ => nn x) (by split <;> norm_num))
      (mem_powerset.mpr (empty_subset B))
    simpa only [prod_empty,ite_eq_left empty,mul_one] using h
  exact div_pos (zero_lt_one.trans_le a) (prod_pos fun x _ => by linarith [nn x])

theorem cubeHazard_bounds (B : Finset X) (odds : X → ℝ) (nn : ∀ x, 0 ≤ odds x)
    (support : I → Finset X) (T : Finset I) (h : ∀ i ∈ T, (support i).Nonempty) (i : I) :
    0 ≤ cubeHazard B odds support T i ∧ cubeHazard B odds support T i ≤ oddsProbability B odds (fun S => support i ⊆ S) := by
  have pos := oddsProbability_avoid_positive B odds nn support (cubePredecessors T i) (fun j hj => h j (mem_filter.mp hj).1)
  unfold cubeHazard
  refine ⟨div_nonneg (oddsProbability_nonneg B odds nn _) pos.le,(div_le_iff₀ pos).mpr ?_⟩
  exact oddsProbability_opposite B odds nn _ _ (fun S T sub _ h => h.trans sub)
    (fun S T sub _ h j hj s => h j hj (s.trans sub))

theorem oddsProbability_avoid_product (B : Finset X) (odds : X → ℝ) (nn : ∀ x, 0 ≤ odds x)
    (support : I → Finset X) (T : Finset I) (h : ∀ i ∈ T, (support i).Nonempty) :
    oddsProbability B odds (cubeAvoid support T) = ∏ i ∈ T, (1-cubeHazard B odds support T i) := by
  induction T using Finset.induction_on_max with
  | empty =>
    rw [prod_empty]
    have t : cubeAvoid support (∅ : Finset I) = (fun _ => True) := by funext S; simp [cubeAvoid]
    rw [t,oddsProbability]
    simp only [ite_true,oddsNormaliser_sum]
    exact div_self (show oddsNormaliser B odds ≠ 0 from (prod_pos fun x _ => by linarith [nn x]).ne')
  | insert i T hi ih =>
    have off : i ∉ T := fun e => lt_irrefl i (hi i e)
    have hp : ∀ j ∈ T, (support j).Nonempty := fun j hj => h j (mem_insert_of_mem hj)
    have prev : cubePredecessors (insert i T) i = T := by
      ext j
      simp only [cubePredecessors,mem_filter,mem_insert]
      constructor
      · rintro ⟨rfl|h,hlt⟩
        · exact (lt_irrefl _ hlt).elim
        · exact h
      · intro h
        exact ⟨Or.inr h,hi j h⟩
    have old (j : I) (hj : j ∈ T) : cubePredecessors (insert i T) j = cubePredecessors T j := by
      ext k
      simp only [cubePredecessors,mem_filter,mem_insert]
      constructor
      · rintro ⟨rfl|h,hlt⟩
        · exact ((not_lt_of_ge (hi j hj).le) hlt).elim
        · exact ⟨h,hlt⟩
      · rintro ⟨h,hlt⟩
        exact ⟨Or.inr h,hlt⟩
    have po : ∀ j ∈ T, (1-cubeHazard B odds support (insert i T) j) = 1-cubeHazard B odds support T j := by
      intro j hj
      unfold cubeHazard
      rw [old j hj]
    rw [prod_insert off,prod_congr rfl po,← ih hp,cubeHazard,prev]
    rw [oddsProbability_congr B odds (Q:=fun S => cubeAvoid support T S ∧ ¬support i ⊆ S) (fun S _ => by
        simp only [cubeAvoid,mem_insert]
        constructor
        · exact fun h => ⟨fun j hj => h j (Or.inr hj),h i (Or.inl rfl)⟩
        · rintro ⟨h,h'⟩ j (rfl|hj)
          · exact h'
          · exact h j hj),oddsProbability_sub_event]
    have eq : oddsProbability B odds (fun S => cubeAvoid support T S ∧ support i ⊆ S) =
        oddsProbability B odds (fun S => support i ⊆ S ∧ cubeAvoid support T S) :=
      oddsProbability_congr B odds (fun _ _ => and_comm)
    rw [eq]
    have pos := oddsProbability_avoid_positive B odds nn support T hp
    field_simp [pos.ne']

end Response.Zigzag.Replica.FibreRepair
