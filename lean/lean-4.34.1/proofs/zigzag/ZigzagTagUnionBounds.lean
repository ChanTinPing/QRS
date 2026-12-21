module

public import ZigzagConditionalTagBound
public import ZigzagTagBonferroni
@[expose] public section

/-! Conditional Bonferroni bounds and product domination in the private-tag cube. -/
open Finset
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

variable {X I : Type} [DecidableEq X]

omit [DecidableEq X] in
theorem oddsProbability_bonferroni (B : Finset X) (odds : X → ℝ) (nn : ∀ x, 0 ≤ odds x)
    (J : Finset I) (events : I → Finset X → Prop) :
    (∑ j ∈ J, oddsProbability B odds (events j)) -
      oddsProbability B odds (fun S => ∃ j ∈ J, events j S) ≤
      ∑ j ∈ J, ∑ k ∈ J.erase j, oddsProbability B odds (fun S => events j S ∧ events k S) := by
  have pos : 0 < oddsNormaliser B odds := prod_pos fun x _ => by linarith [nn x]
  have eq (P : Finset X → Prop) :
      oddsProbability B odds P = eventMass B.powerset (fun S => ∏ x ∈ S, odds x) P / oddsNormaliser B odds := by
    unfold oddsProbability oddsSum eventMass
    congr 1
    refine sum_congr rfl fun S _ => ?_
    by_cases h : P S <;> simp [h]
  simp_rw [eq,← sum_div,← sub_div]
  exact div_le_div_of_nonneg_right
    (eventMass_bonferroni _ _ (fun S _ => prod_nonneg fun x _ => nn x) J events) pos.le

theorem oddsProbability_extend_product (B : Finset X) (odds : X → ℝ) (nn : ∀ x, 0 ≤ odds x)
    (A : Finset X) (Q : Finset X → Prop)
    (mono : ∀ S T : Finset X, S ⊆ T → T ⊆ B → Q S → Q T) :
    oddsProbability B odds (fun S => A ⊆ S) * oddsProbability B odds Q ≤
      oddsProbability B odds (fun S => A ⊆ S ∧ Q S) := by
  have pos : 0 < oddsNormaliser B odds := prod_pos fun x _ => by linarith [nn x]
  let ind (P : Finset X → Prop) (S : Finset X) : ℝ := if P S then 1 else 0
  let p (S : Finset X) := A ⊆ S
  have ind_mono (P : Finset X → Prop)
      (hm : ∀ S T : Finset X, S ⊆ T → T ⊆ B → P S → P T) :
      ∀ S T : Finset X, S ⊆ T → T ⊆ B → ind P S ≤ ind P T := by
    intro S T sub ss
    unfold ind
    by_cases h : P S
    · rw [ite_eq_left h,ite_eq_left (hm S T sub ss h)]
    · rw [ite_eq_right h]
      split <;> norm_num
  have h := odds_harris B odds (ind p) (ind Q) nn
    (ind_mono p (fun _ _ sub _ h => h.trans sub)) (ind_mono Q mono)
  rw [oddsNormaliser_sum] at h
  have eq (S : Finset X) : ind (fun S => p S ∧ Q S) S = ind p S*ind Q S := by
    unfold ind
    by_cases hp : p S <;> by_cases hq : Q S <;> simp [hp,hq]
  unfold oddsProbability
  change oddsSum B odds (ind p)/_ * (oddsSum B odds (ind Q)/_) ≤ oddsSum B odds (ind (fun S => p S ∧ Q S))/_
  rw [funext eq,div_mul_div_comm,div_le_div_iff₀ (mul_pos pos pos) pos]
  convert mul_le_mul_of_nonneg_right h pos.le using 1
  ring

theorem cubeAvoid_conditioned_drop (B F : Finset X) (odds : X → ℝ) (nn : ∀ x, 0 ≤ odds x)
    (support : I → Finset X) (N : Finset I) (hF : F ⊆ B)
    (positive : 0 < oddsProbability B odds (cubeAvoid support N)) :
    |oddsProbability B odds (fun S => F ⊆ S ∧ cubeAvoid support N S)/
        oddsProbability B odds (cubeAvoid support N)-oddsProbability B odds (fun S => F ⊆ S)| ≤
      ∑ k ∈ N.filter (fun k => ¬ Disjoint (support k) F),
        oddsProbability B odds (fun S => F ⊆ S ∧ support k ⊆ S) := by
  let D := N.filter (fun k => Disjoint (support k) F)
  let K := N.filter (fun k => ¬ Disjoint (support k) F)
  have eq : D∪K = N := by
    ext k
    simp only [D,K,mem_union,mem_filter]
    tauto
  have h := cubeAvoid_conditioned_bounds B F odds nn hF support D K
    (fun k hk => (mem_filter.mp hk).2) (by rwa [eq])
  rw [eq] at h
  rw [abs_of_nonpos (sub_nonpos.mpr h.2)]
  linarith [h.1]

theorem cubeAvoid_force (B F : Finset X) (odds : X → ℝ) (nn : ∀ x, 0 ≤ odds x)
    (support : I → Finset X) (N : Finset I) (hF : F ⊆ B) (P : Finset X → Prop) :
    oddsProbability B odds (fun S => (F ⊆ S ∧ cubeAvoid support N S) ∧ P S) =
      oddsProbability B odds (fun S => F ⊆ S)*
        oddsProbability (B\F) odds (fun S => cubeAvoid (fun i => support i\F) N S ∧ P (F∪S)) := by
  have e (i : I) (S : Finset X) : support i ⊆ F∪S ↔ support i\F ⊆ S := by
    constructor
    · exact fun h x hx => (mem_union.mp (h (mem_sdiff.mp hx).1)).resolve_left (mem_sdiff.mp hx).2
    · intro h x hx
      by_cases h' : x ∈ F
      · exact mem_union_left _ h'
      · exact mem_union_right _ (h (mem_sdiff.mpr ⟨hx,h'⟩))
  rw [oddsProbability_congr B odds (Q:=fun S => F ⊆ S ∧ (cubeAvoid support N S ∧ P S))
    (fun _ _ => and_assoc),oddsProbability_force_on B F odds nn hF]
  congr 1
  apply oddsProbability_congr
  intro S _
  simp only [cubeAvoid,e]

end Response.Zigzag.Replica.FibreRepair
