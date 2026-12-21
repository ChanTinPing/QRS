module

public import ZigzagTagUnionBounds
public import ZigzagOrderedHazards
@[expose] public section

/-! Conditional union estimates in probability units, including the
same bounds with a common required monomial in each event. -/
open Finset
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

variable {X I : Type} [DecidableEq X]

def cubeCond (B : Finset X) (odds : X → ℝ) (Q P : Finset X → Prop) : ℝ :=
  oddsProbability B odds (fun S => Q S ∧ P S)/oddsProbability B odds Q

omit [DecidableEq X] in
theorem cubeCond_nonneg (B : Finset X) (odds : X → ℝ) (nn : ∀ x, 0 ≤ odds x)
    (Q P : Finset X → Prop) : 0 ≤ cubeCond B odds Q P :=
  div_nonneg (oddsProbability_nonneg B odds nn _) (oddsProbability_nonneg B odds nn _)

omit [DecidableEq X] in
theorem cubeCond_union_bounds (B : Finset X) (odds : X → ℝ) (nn : ∀ x, 0 ≤ odds x)
    (Q : Finset X → Prop) (J : Finset I) (events : I → Finset X → Prop) :
    let c := cubeCond B odds Q
    let a := ∑ j ∈ J, c (events j)
    let u := c (fun S => ∃ j ∈ J, events j S)
    0 ≤ u ∧ u ≤ a ∧ a-u ≤ ∑ j ∈ J, ∑ k ∈ J.erase j, c (fun S => events j S ∧ events k S) := by
  intro c a u
  let e (j : I) (S : Finset X) := Q S ∧ events j S
  have congr : oddsProbability B odds (fun S => Q S ∧ ∃ j ∈ J, events j S) =
      oddsProbability B odds (fun S => ∃ j ∈ J, e j S) := by
    apply oddsProbability_congr
    intro S _
    constructor
    · rintro ⟨h,j,hj,h'⟩
      exact ⟨j,hj,h,h'⟩
    · rintro ⟨j,hj,h,h'⟩
      exact ⟨h,j,hj,h'⟩
  refine ⟨cubeCond_nonneg B odds nn _ _,?_,?_⟩
  · unfold a u c cubeCond
    rw [congr,← sum_div]
    exact div_le_div_of_nonneg_right (oddsProbability_union_le B odds nn J e) (oddsProbability_nonneg B odds nn _)
  · unfold a u c cubeCond
    rw [congr,← sum_div,← sub_div]
    simp only [← sum_div]
    refine div_le_div_of_nonneg_right ((oddsProbability_bonferroni B odds nn J e).trans_eq ?_)
      (oddsProbability_nonneg B odds nn _)
    refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => oddsProbability_congr B odds (fun S _ => ?_)
    unfold e
    tauto

theorem cubeCond_avoid_mono (B : Finset X) (odds : X → ℝ) (nn : ∀ x, 0 ≤ odds x)
    (support : I → Finset X) (N : Finset I) (P : Finset X → Prop)
    (mono : ∀ S T : Finset X, S ⊆ T → T ⊆ B → P S → P T)
    (pos : 0 < oddsProbability B odds (cubeAvoid support N)) :
    cubeCond B odds (cubeAvoid support N) P ≤ oddsProbability B odds P := by
  apply (div_le_iff₀ pos).mpr
  rw [oddsProbability_congr B odds (Q:=fun S => P S ∧ cubeAvoid support N S) (fun _ _ => and_comm)]
  exact oddsProbability_opposite B odds nn P (cubeAvoid support N) mono
    (fun _ _ sub _ h i hi hs => h i hi (hs.trans sub))

theorem cubeCond_avoid_drop (B F : Finset X) (odds : X → ℝ) (nn : ∀ x, 0 ≤ odds x)
    (support : I → Finset X) (N : Finset I) (hF : F ⊆ B)
    (pos : 0 < oddsProbability B odds (cubeAvoid support N)) :
    |cubeCond B odds (cubeAvoid support N) (fun S => F ⊆ S) -
        oddsProbability B odds (fun S => F ⊆ S)| ≤
      ∑ k ∈ N.filter (fun k => ¬ Disjoint (support k) F), oddsProbability B odds (fun S => F ⊆ S ∧ support k ⊆ S) := by
  unfold cubeCond
  rw [oddsProbability_congr B odds (Q:=fun S => F ⊆ S ∧ cubeAvoid support N S) (fun _ _ => and_comm)]
  exact cubeAvoid_conditioned_drop B F odds nn support N hF pos

end Response.Zigzag.Replica.FibreRepair
