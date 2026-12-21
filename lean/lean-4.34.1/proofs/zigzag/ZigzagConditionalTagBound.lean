module

public import ZigzagTagConditioning
@[expose] public section

/-! Conditional tag bounds under avoidance. Conditioning on nonneighbors
costs at most the sum of the joint probabilities with the remaining
neighbors, including after forces are added to the cube. -/
open Finset
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

variable {X I : Type} [DecidableEq X]

omit [DecidableEq X] in
theorem oddsProbability_nonneg (B : Finset X) (odds : X → ℝ) (nn : ∀ x, 0 ≤ odds x)
    (P : Finset X → Prop) : 0 ≤ oddsProbability B odds P := by
  unfold oddsProbability oddsSum oddsNormaliser
  refine div_nonneg (sum_nonneg fun S _ => mul_nonneg (prod_nonneg fun x _ => nn x) ?_)
    (prod_nonneg fun x _ => by linarith [nn x])
  dsimp only
  split <;> norm_num

omit [DecidableEq X] in
theorem oddsProbability_mono (B : Finset X) (odds : X → ℝ) (nn : ∀ x, 0 ≤ odds x)
    {P Q : Finset X → Prop} (sub : ∀ S ⊆ B, P S → Q S) :
    oddsProbability B odds P ≤ oddsProbability B odds Q := by
  unfold oddsProbability oddsNormaliser
  apply div_le_div_of_nonneg_right _ (prod_nonneg fun x _ => by linarith [nn x])
  apply oddsSum_mono B odds nn
  intro S hs
  by_cases hp : P S
  · rw [ite_eq_left hp,ite_eq_left (sub S hs hp)]
  · rw [ite_eq_right hp]
    split <;> norm_num

theorem oddsProbability_opposite (B : Finset X) (odds : X → ℝ) (nn : ∀ x, 0 ≤ odds x)
    (P Q : Finset X → Prop)
    (hp : ∀ S T, S ⊆ T → T ⊆ B → P S → P T)
    (hq : ∀ S T, S ⊆ T → T ⊆ B → Q T → Q S) :
    oddsProbability B odds (fun S => P S ∧ Q S) ≤ oddsProbability B odds P * oddsProbability B odds Q := by
  let f (S : Finset X) : ℝ := if P S then 1 else 0
  let g (S : Finset X) : ℝ := if Q S then 1 else 0
  have fmono : ∀ S T, S ⊆ T → T ⊆ B → f S ≤ f T := by
    intro S T sub hT
    by_cases h : P S
    · rw [show f S = 1 from ite_eq_left h,show f T = 1 from ite_eq_left (hp S T sub hT h)]
    · rw [show f S = 0 from ite_eq_right h]
      unfold f
      split <;> norm_num
  have gmono : ∀ S T, S ⊆ T → T ⊆ B → g T ≤ g S := by
    intro S T sub hT
    by_cases h : Q T
    · rw [show g T = 1 from ite_eq_left h,show g S = 1 from ite_eq_left (hq S T sub hT h)]
    · rw [show g T = 0 from ite_eq_right h]
      unfold g
      split <;> norm_num
  have eq (S : Finset X) : @ite ℝ (P S ∧ Q S) (Classical.propDecidable _) 1 0 = f S*g S := by
    unfold f g
    by_cases h : P S <;> by_cases q : Q S <;> simp [h,q]
  have h := odds_harris_opposite B odds f g nn fmono gmono
  rw [oddsNormaliser_sum] at h
  have pos : 0 < oddsNormaliser B odds := by unfold oddsNormaliser; exact prod_pos fun x _ => by linarith [nn x]
  unfold oddsProbability
  change oddsSum B odds _/oddsNormaliser B odds ≤
    oddsSum B odds f/oddsNormaliser B odds * (oddsSum B odds g/oddsNormaliser B odds)
  rw [funext eq,div_mul_div_comm]
  apply (le_div_iff₀ (mul_pos pos pos)).mpr
  rw [mul_comm (oddsNormaliser B odds),← mul_assoc,div_mul_cancel₀ _ pos.ne',mul_comm]
  exact h

omit [DecidableEq X] in
theorem oddsProbability_union_le (B : Finset X) (odds : X → ℝ) (nn : ∀ x, 0 ≤ odds x)
    (T : Finset I) (P : I → Finset X → Prop) :
    oddsProbability B odds (fun S => ∃ j ∈ T, P j S) ≤ ∑ j ∈ T, oddsProbability B odds (P j) := by
  unfold oddsProbability
  rw [← sum_div]
  refine div_le_div_of_nonneg_right ?_ (by unfold oddsNormaliser; exact prod_nonneg fun x _ => by linarith [nn x])
  unfold oddsSum
  rw [sum_comm]
  simp_rw [← mul_sum]
  refine sum_le_sum fun S _ => mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun x _ => nn x)
  by_cases h : ∃ j ∈ T, P j S
  · rw [ite_eq_left h]
    obtain ⟨j,hj,hP⟩ := h
    have a := single_le_sum (f:=fun i => if P i S then (1:ℝ) else 0) (fun _ _ => by split <;> norm_num) hj
    simpa only [ite_eq_left hP] using a
  · rw [ite_eq_right h]
    exact sum_nonneg fun i _ => by split <;> norm_num

theorem oddsProbability_force_on (B F : Finset X) (odds : X → ℝ) (nn : ∀ x, 0 ≤ odds x)
    (hF : F ⊆ B) (P : Finset X → Prop) :
    oddsProbability B odds (fun S => F ⊆ S ∧ P S) =
      oddsProbability B odds (fun S => F ⊆ S)*oddsProbability (B\F) odds (fun S => P (F∪S)) := by
  rw [oddsProbability_congr B odds (Q:=fun S => F ⊆ S ∧ P (F∪(S\F))) (fun S _ => ?_),
    oddsProbability_force B F odds (fun S => P (F∪S)) hF nn]
  refine and_congr_right (fun hs => ?_)
  rw [union_comm F,sdiff_union_of_subset hs]

theorem forced_monotone_avoid_bound (B F : Finset X) (odds : X → ℝ) (nn : ∀ x, 0 ≤ odds x)
    (hF : F ⊆ B) (support : I → Finset X) (N : Finset I) (dis : ∀ j ∈ N, Disjoint (support j) F)
    (A : Finset X) :
    oddsProbability B odds (fun S => F ⊆ S ∧ A ⊆ S ∧ cubeAvoid support N S) ≤
      oddsProbability B odds (fun S => F ⊆ S ∧ A ⊆ S)*oddsProbability B odds (cubeAvoid support N) := by
  rw [oddsProbability_force_on B F odds nn hF (fun S => A ⊆ S ∧ cubeAvoid support N S),
    oddsProbability_force_on B F odds nn hF (fun S => A ⊆ S)]
  have e (S : Finset X) : cubeAvoid support N (F∪S) ↔ cubeAvoid support N S := by
    constructor
    · exact fun h i hi hs => h i hi (hs.trans subset_union_right)
    · intro h i hi hs
      apply h i hi
      intro e he
      exact (mem_union.mp (hs he)).resolve_left (fun hf => disjoint_left.mp (dis i hi) he hf)
  have h := oddsProbability_opposite (B\F) odds nn (fun S => A ⊆ F∪S) (cubeAvoid support N)
    (fun S T sub _ hs => hs.trans (union_subset_union Subset.rfl sub))
    (fun S T sub _ h i hi ss => h i hi (ss.trans sub))
  rw [oddsProbability_congr (B\F) odds (P:=fun S => A ⊆ F∪S ∧ cubeAvoid support N (F∪S))
    (Q:=fun S => A ⊆ F∪S ∧ cubeAvoid support N S) (fun S _ => and_congr_right (fun _ => e S))]
  have free : oddsProbability (B\F) odds (cubeAvoid support N) = oddsProbability B odds (cubeAvoid support N) := by
    rw [← oddsProbability_sdiff B F odds (cubeAvoid support N) hF nn]
    apply oddsProbability_congr B odds
    intro S _
    rw [← e (S\F)]
    exact ⟨fun h i hi s => h i hi (s.trans (by
      intro x hx
      by_cases h' : x ∈ F
      · exact mem_union_left _ h'
      · exact mem_union_right _ (mem_sdiff.mpr ⟨hx,h'⟩))),
      fun h i hi s => h i hi (fun x hx => (mem_union.mp (s hx)).elim
        (fun hf => False.elim (disjoint_left.mp (dis i hi) hx hf)) (fun hz => (mem_sdiff.mp hz).1))⟩
  rw [free] at h
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left h (oddsProbability_nonneg B odds nn _)

set_option maxHeartbeats 500000 in
/-- Conditioning on the full avoidance set changes a monomial probability
by at most its joint mass with the neighboring avoidance rules. -/
theorem cubeAvoid_conditioned_bounds (B F : Finset X) (odds : X → ℝ) (nn : ∀ x, 0 ≤ odds x)
    (hF : F ⊆ B) (support : I → Finset X) (N J : Finset I) (dis : ∀ j ∈ N, Disjoint (support j) F)
    (positive : 0 < oddsProbability B odds (cubeAvoid support (N∪J))) :
    let p := oddsProbability B odds (fun S => F ⊆ S)
    let d := oddsProbability B odds (cubeAvoid support (N∪J))
    let w := oddsProbability B odds (fun S => F ⊆ S ∧ cubeAvoid support (N∪J) S)
    p - (∑ j ∈ J, oddsProbability B odds (fun S => F ⊆ S ∧ support j ⊆ S)) ≤ w/d ∧ w/d ≤ p := by
  intro p d w
  let r := oddsProbability B odds (cubeAvoid support N)
  let M (S : Finset X) := ∃ j ∈ J, support j ⊆ S
  let a := ∑ j ∈ J, oddsProbability B odds (fun S => F ⊆ S ∧ support j ⊆ S)
  have e (S : Finset X) : cubeAvoid support (N∪J) S ↔ cubeAvoid support N S ∧ ¬M S := by
    simp only [cubeAvoid,mem_union,M]
    constructor
    · intro h
      refine ⟨fun i hi => h i (Or.inl hi),?_⟩
      rintro ⟨i,hi,subset⟩
      exact h i (Or.inr hi) subset
    · rintro ⟨h,h'⟩ i (hi|hi)
      · exact h i hi
      · exact fun sub => h' ⟨i,hi,sub⟩
  have dp : 0 < d := positive
  have dr : d ≤ r := oddsProbability_mono B odds nn (fun S _ h => ((e S).mp h).1)
  have rp : 0 < r := dp.trans_le dr
  have wnn : 0 ≤ w := oddsProbability_nonneg B odds nn _
  have idw : w = p*r - oddsProbability B odds (fun S => (F ⊆ S ∧ cubeAvoid support N S) ∧ M S) := by
    unfold w
    rw [oddsProbability_congr B odds (Q:=fun S => (F ⊆ S ∧ cubeAvoid support N S) ∧ ¬ M S)
      (fun S _ => by rw [e S,and_assoc]),oddsProbability_sub_event,cubeAvoid_independent B F odds support N hF nn dis]
  have ub : oddsProbability B odds (fun S => (F ⊆ S ∧ cubeAvoid support N S) ∧ M S) ≤ r*a := by
    rw [oddsProbability_congr B odds (Q:=fun S => ∃ j ∈ J, F ⊆ S ∧ support j ⊆ S ∧ cubeAvoid support N S)
      (fun S _ => by
        unfold M
        constructor
        · rintro ⟨⟨f,n⟩,j,hj,h⟩
          exact ⟨j,hj,f,h,n⟩
        · rintro ⟨j,hj,f,h,n⟩
          exact ⟨⟨f,n⟩,j,hj,h⟩)]
    refine (oddsProbability_union_le B odds nn J _).trans ?_
    unfold a
    rw [mul_sum]
    exact sum_le_sum fun j _ => (forced_monotone_avoid_bound B F odds nn hF support N dis (support j)).trans_eq (mul_comm _ _)
  constructor
  · calc
      p-a = (p*r-r*a)/r := by field_simp [rp.ne']
      _ ≤ w/r := by rw [idw]; exact div_le_div_of_nonneg_right (sub_le_sub_left ub _) rp.le
      _ ≤ w/d := div_le_div_of_nonneg_left wnn dp dr
  · apply (div_le_iff₀ dp).mpr
    exact oddsProbability_opposite B odds nn (fun S => F ⊆ S) (cubeAvoid support (N∪J))
      (fun _ _ sub _ h => h.trans sub) (fun _ _ sub _ h i hi hs => h i hi (hs.trans sub))

end Response.Zigzag.Replica.FibreRepair
