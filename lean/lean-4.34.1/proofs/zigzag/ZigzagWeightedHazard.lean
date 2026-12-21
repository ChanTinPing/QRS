module

public import ZigzagTagHazard
public import ZigzagOrderedHazards
@[expose] public section

/-! Weighted hazard expansion. Keeping the forced probabilities
multiplied by the current marginal permits zero private tag weights. -/
open Finset
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

theorem tagHazard_weighted_error {a b u v a₀ b₀ p : ℝ} (hp : 0 ≤ p)
    (hu : 0 ≤ u) (ha : u ≤ a) (hb : v ≤ b) (small : a ≤ 1/2) :
    |(p-v)/(1-u) - (p-(b₀-p*a₀))| ≤
      2*(p*(a-u)+(b-v)+u*|p*a-b|)+p*|a-a₀|+|b-b₀| := by
  have pos : 0 < 1-u := by linarith
  have e : (p-v)/(1-u)-(p-(b₀-p*a₀)) =
      (-(p*(a-u))+(b-v)+u*(p*a-b))/(1-u)+p*(a-a₀)-(b-b₀) := by
    field_simp [pos.ne']
    ring
  have e₁ : |-(p*(a-u))+(b-v)+u*(p*a-b)| ≤ p*(a-u)+(b-v)+u*|p*a-b| := by
    refine (abs_add_le ..).trans ?_
    rw [abs_mul,abs_of_nonneg hu]
    apply add_le_add _ le_rfl
    exact (abs_add_le ..).trans_eq (by rw [abs_neg,abs_of_nonneg (mul_nonneg hp (sub_nonneg.mpr ha)),
      abs_of_nonneg (sub_nonneg.mpr hb)])
  have e₂ : |(-(p*(a-u))+(b-v)+u*(p*a-b))/(1-u)| ≤ 2*(p*(a-u)+(b-v)+u*|p*a-b|) := by
    rw [abs_div,abs_of_pos pos]
    refine (div_le_div_of_nonneg_right e₁ pos.le).trans ((div_le_iff₀ pos).mpr ?_)
    have hn : 0 ≤ p*(a-u)+(b-v)+u*|p*a-b| := by
      positivity [sub_nonneg.mpr ha,sub_nonneg.mpr hb]
    nlinarith only [mul_nonneg hn (show 0 ≤ 1-2*u by linarith)]
  rw [e,sub_eq_add_neg]
  refine (abs_add_le ..).trans (add_le_add ?_ (abs_neg _).le)
  refine (abs_add_le ..).trans (add_le_add e₂ ?_)
  rw [abs_mul,abs_of_nonneg hp]

variable {X I : Type} [DecidableEq X]

theorem cubeAvoid_hazard_ratio_weighted (B F : Finset X) (odds : X → ℝ) (support : I → Finset X)
    (N J : Finset I) (hF : F ⊆ B) (nn : ∀ x, 0 ≤ odds x)
    (dis : ∀ i ∈ N, Disjoint (support i) F)
    (positive : 0 < oddsProbability B odds (cubeAvoid support N)) :
    let M := (fun S : Finset X => ∃ j ∈ J, support j ⊆ S)
    let p := oddsProbability B odds (fun S => F ⊆ S)
    let r := oddsProbability B odds (cubeAvoid support N)
    let u := oddsProbability B odds (fun S => cubeAvoid support N S ∧ M S)/r
    let v := oddsProbability B odds (fun S => cubeAvoid support N S ∧ F ⊆ S ∧ M S)/r
    oddsProbability B odds (fun S => F ⊆ S ∧ cubeAvoid support (N ∪ J) S)/
        oddsProbability B odds (cubeAvoid support (N ∪ J)) = (p-v)/(1-u) := by
  intro M p r u v
  have e (S : Finset X) : cubeAvoid support (N ∪ J) S ↔ cubeAvoid support N S ∧ ¬ M S := by
    simp only [cubeAvoid,mem_union,M]
    constructor
    · intro h
      refine ⟨fun i hi => h i (Or.inl hi),?_⟩
      rintro ⟨i,hi,subset⟩
      exact h i (Or.inr hi) subset
    · rintro ⟨h,h'⟩ i (hi|hi)
      · exact h i hi
      · exact fun sub => h' ⟨i,hi,sub⟩
  have den : oddsProbability B odds (cubeAvoid support (N ∪ J)) = r*(1-u) := by
    rw [oddsProbability_congr B odds (fun S _ => e S),oddsProbability_sub_event]
    change r-_ = r*(1-u)
    unfold u
    rw [mul_sub,mul_one,mul_div_cancel₀ _ positive.ne']
  have num : oddsProbability B odds (fun S => F ⊆ S ∧ cubeAvoid support (N ∪ J) S) = r*(p-v) := by
    rw [oddsProbability_congr B odds
      (Q:=fun S => (F ⊆ S ∧ cubeAvoid support N S) ∧ ¬ M S) (fun S _ => by rw [e S,and_assoc]),
      oddsProbability_sub_event,cubeAvoid_independent B F odds support N hF nn dis]
    rw [oddsProbability_congr B odds (P:=fun S => (F ⊆ S ∧ cubeAvoid support N S) ∧ M S)
      (Q:=fun S => cubeAvoid support N S ∧ F ⊆ S ∧ M S) (fun S _ => by tauto)]
    change p*r-_ = r*(p-v)
    unfold v
    rw [mul_sub,mul_div_cancel₀ _ positive.ne',mul_comm p r]
  rw [num,den,mul_div_mul_left _ _ positive.ne']

end Response.Zigzag.Replica.FibreRepair
