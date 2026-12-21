module

public import Response.Regular.Replace
@[expose] public section

noncomputable section
namespace Response.Regular
variable {B Ω : Type*} [Fintype B] [Fintype Ω] [DecidableEq B]

def conditionalValue (c : Ω → B) (p w : Ω → ℝ) (a : B) :=
  fiber c (fun x => p x*w x) a / fiber c p a

omit [Fintype B] in
theorem conditional_replace (c : Ω → B) (p : Ω → ℝ) {d : ℕ}
    (v : Ω → Fin d → ℝ) (a : B) (ha : 0 < fiber c p a) :
    conditionalValue c p (fun x => ∏ i, (1+v x i)) a =
      1 + conditionalValue c p (fun x => ∑ i, v x i) a +
        conditionalValue c p (fun x => remainder₂ Finset.univ (v x)) a := by
  have norm : 1 = fiber c p a / fiber c p a := (div_self ha.ne').symm
  unfold conditionalValue
  conv_rhs => lhs; lhs; rw [norm]
  rw [← add_div,← add_div]
  apply congrArg (fun x : ℝ => x/fiber c p a)
  unfold fiber
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  split
  · dsimp only; rw [second_replace _ (v x)]; ring
  · ring

/-- If the test on each port is a centred row increment, the conditional
linear terms cancel exactly in the original centre law. -/
theorem conditional_cancel (c : Ω → B) (p : Ω → ℝ) {d : ℕ}
    {ports : Ω → Fin d → B × B} {H : B → B → ℝ}
    (law : PortLaw p ports H) (inc : B → B → ℝ)
    (centred : ∀ a, ∑ b, H a b * inc a b = 0)
    (ref : ∀ a, 0 < fiber c p a) :
    (∑ a, fiber c p a * conditionalValue c p
      (fun x => ∑ j, inc (ports x j).1 (ports x j).2) a) = 0 := by
  let w := fun x => ∑ j, inc (ports x j).1 (ports x j).2
  have norm (a : B) : fiber c p a * conditionalValue c p w a =
      fiber c (fun x => p x*w x) a := mul_div_cancel₀ _ (ref a).ne'
  change (∑ a, fiber c p a * conditionalValue c p w a) = 0
  simp_rw [norm]
  unfold fiber
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq,Finset.mem_univ,↓reduceIte]
  simpa only [centred,Finset.sum_const_zero,mul_zero] using law inc

omit [DecidableEq B] in
theorem relative_increment (P g : B → ℝ) (m : ℝ) (same : ∑ b, g b = ∑ b, P b)
    (support : ∀ b, P b = 0 → g b = 0) :
    (∑ b, m * P b * (g b / P b - 1)) = 0 := by
  have point (b) : m * P b * (g b / P b - 1) = m * (g b-P b) := by
    by_cases h : P b = 0
    · simp [h,support b h]
    · field_simp
  simp only [point, ← Finset.mul_sum, Finset.sum_sub_distrib,same,sub_self,mul_zero]

/-- The linear term used in star_sum cancels in the reference law.
A one-sided estimate of the conditional pair remainder suffices wherever
the conditional product is positive. -/
theorem replacement_log (c : Ω → B) (p : Ω → ℝ) {d : ℕ}
    {ports : Ω → Fin d → B × B} {H : B → B → ℝ}
    (law : PortLaw p ports H) (inc : B → B → ℝ)
    (centred : ∀ a, ∑ b, H a b * inc a b = 0)
    (ref : ∀ a, 0 < fiber c p a) :
    let v := fun x j => inc (ports x j).1 (ports x j).2
    let G := conditionalValue c p (fun x => ∏ j, (1+v x j))
    let J := conditionalValue c p (fun x => ∑ j, v x j)
    (∑ a, fiber c p a * J a) = 0 ∧
      ∀ a, 0 < G a → Real.log (G a)-J a ≤
        conditionalValue c p (fun x => remainder₂ Finset.univ (v x)) a := by
  intro v G J
  refine ⟨conditional_cancel c p law inc centred ref, ?_⟩
  intro a ha
  have g : G a = 1 + J a + conditionalValue c p (fun x => remainder₂ Finset.univ (v x)) a :=
    conditional_replace c p v a (ref a)
  linarith only [g,Real.log_le_sub_one_of_pos ha]

end Response.Regular
