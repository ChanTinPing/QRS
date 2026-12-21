module

public import Response.Zigzag.Menu
public import ZigzagTagWeight
@[expose] public section

/-! Harris's inequality for the finite signed edge-field law. Positive
present odds allow nonuniform coordinates. Reweighting by the negative
independent-set tag factor can only reduce the cost of joint absences. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

variable {X : Type} [DecidableEq X]

def oddsSum (B : Finset X) (odds : X → ℝ) (f : Finset X → ℝ) : ℝ :=
  ∑ S ∈ B.powerset, (∏ x ∈ S, odds x) * f S

private theorem oddsSum_insert {B : Finset X} {x : X} (hx : x ∉ B) (odds : X → ℝ) (f : Finset X → ℝ) :
    oddsSum (insert x B) odds f = oddsSum B odds f + odds x*oddsSum B odds (fun S => f (insert x S)) := by
  rw [oddsSum, Menu.split_cube B x hx (fun S => (∏ y ∈ S, odds y)*f S)]
  unfold oddsSum
  rw [mul_sum]
  congr 1
  refine sum_congr rfl fun S hS => ?_
  rw [prod_insert (fun h => hx (mem_powerset.mp hS h)), mul_assoc]

omit [DecidableEq X] in
theorem oddsSum_mono (B : Finset X) (odds : X → ℝ) (nn : ∀ x, 0 ≤ odds x)
    {f g : Finset X → ℝ} (h : ∀ S ⊆ B, f S ≤ g S) : oddsSum B odds f ≤ oddsSum B odds g := by
  exact sum_le_sum fun S hS => mul_le_mul_of_nonneg_left (h S (mem_powerset.mp hS)) (prod_nonneg fun x _ => nn x)

theorem odds_harris (B : Finset X) (odds : X → ℝ) (f g : Finset X → ℝ)
    (nn : ∀ x, 0 ≤ odds x)
    (hf : ∀ S T, S ⊆ T → T ⊆ B → f S ≤ f T)
    (hg : ∀ S T, S ⊆ T → T ⊆ B → g S ≤ g T) :
    oddsSum B odds f * oddsSum B odds g ≤
      oddsSum B odds (fun _ => 1) * oddsSum B odds (fun S => f S*g S) := by
  induction B using Finset.induction_on generalizing f g with
  | empty => simp [oddsSum]
  | @insert x B hx ih =>
    have h₀ := ih f g (fun S T h h' => hf S T h (h'.trans (subset_insert _ _)))
      (fun S T h h' => hg S T h (h'.trans (subset_insert _ _)))
    have h₁ := ih (fun S => f (insert x S)) (fun S => g (insert x S))
      (fun S T h h' => hf _ _ (insert_subset_insert x h) (insert_subset_insert x h'))
      (fun S T h h' => hg _ _ (insert_subset_insert x h) (insert_subset_insert x h'))
    have cross := mul_nonneg (sub_nonneg.mpr (oddsSum_mono B odds nn (fun S h =>
      hf S (insert x S) (subset_insert _ _) (insert_subset_insert x h))))
      (sub_nonneg.mpr (oddsSum_mono B odds nn (fun S h =>
        hg S (insert x S) (subset_insert _ _) (insert_subset_insert x h))))
    simp only [oddsSum_insert hx]
    nlinarith only [h₀,mul_le_mul_of_nonneg_left h₀ (nn x),mul_le_mul_of_nonneg_left h₁ (nn x),
      mul_le_mul_of_nonneg_left h₁ (sq_nonneg (odds x)),mul_nonneg (nn x) cross]

theorem odds_harris_opposite (B : Finset X) (odds : X → ℝ) (f g : Finset X → ℝ)
    (nn : ∀ x, 0 ≤ odds x)
    (hf : ∀ S T, S ⊆ T → T ⊆ B → f S ≤ f T)
    (hg : ∀ S T, S ⊆ T → T ⊆ B → g T ≤ g S) :
    oddsSum B odds (fun _ => 1) * oddsSum B odds (fun S => f S*g S) ≤
      oddsSum B odds f * oddsSum B odds g := by
  have h := odds_harris B odds f (fun S => -g S) nn hf (fun S T h h' => neg_le_neg (hg S T h h'))
  unfold oddsSum at h ⊢
  simp only [mul_neg,sum_neg_distrib] at h
  linarith

variable {n : ℕ} {I : Type*}

theorem tagPenalty_monotone (T : Finset I) (E : I → ER.Edges n) (γ : I → ℝ)
    (nn : ∀ i, 0 ≤ γ i) {G H : Graph n} (sub : G.val ⊆ H.val) :
    tagPenalty T E γ G ≤ tagPenalty T E γ H := by
  refine exp_le_exp.mpr (neg_le_neg (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (nn i)))
  unfold Zigzag.miss
  by_cases h : Disjoint H.val (E i)
  · rw [ite_eq_left h,ite_eq_left (h.mono_left sub)]
  · rw [ite_eq_right h]
    split <;> norm_num

end Response.Zigzag.Replica.FibreRepair
