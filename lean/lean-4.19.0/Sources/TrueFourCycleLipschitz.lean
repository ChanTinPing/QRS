module

public import BookPrivateCavitySameMC4Expansion
@[expose] public section

/-! Deterministic edit bound on a common handoff. Both terminal
continuations are subgraphs of that handoff, including the
counterfactual resampled continuation. The separate diagonal
two-step term is not mistaken for an off-diagonal codegree. -/
namespace JSP960.TrueFourCycle
open JSP960.BookPrivateCavity.SameM
open scoped BigOperators
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def walk3Entry (S : V → V → ℝ) (x y : V) : ℝ :=
  ∑ a, ∑ b, S x a * S a b * S b y

def wrapRimIndicator (u v a b : V) : ℝ :=
  if a = u ∧ b = v then 1 else if a = v ∧ b = u then 1 else 0

def c4FirstRimEnvelope (S : V → V → ℝ) (u v a b c d : V) : ℝ :=
  wrapRimIndicator u v a b * (S b c * S c d * S d a)

theorem cycleFold_mono (f g : V → V → V → V → ℝ) (h : ∀ a b c d, f a b c d ≤ g a b c d) :
    cycleFold f ≤ cycleFold g := by
  unfold cycleFold
  refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
    Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun d _ => ?_
  split
  · exact h _ _ _ _
  · exact le_rfl

theorem cycleFold_abs (f : V → V → V → V → ℝ) :
    |cycleFold f| ≤ cycleFold (fun a b c d => |f a b c d|) := by
  unfold cycleFold
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro a _
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro b _
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro c _
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro d _
  split <;> simp

theorem first_rim_envelope_sum_le (S : V → V → ℝ) (hS : ∀ a b, 0 ≤ S a b)
    (u v : V) :
    cycleFold (c4FirstRimEnvelope S u v) ≤ walk3Entry S u v+walk3Entry S v u := by
  classical
  unfold cycleFold
  calc
    _ ≤ ∑ a,∑ b,∑ c,∑ d,
        ((if a = u ∧ b = v then (S b c*S c d*S d a) else 0) +
         (if a = v ∧ b = u then (S b c*S c d*S d a) else 0)) := by
      refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
        Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun d _ => ?_
      unfold c4FirstRimEnvelope wrapRimIndicator
      have hN : 0 ≤ S b c*S c d*S d a := mul_nonneg (mul_nonneg (hS _ _) (hS _ _)) (hS _ _)
      by_cases hd : distinctCycle a b c d
      · rw [ite_eq_left hd]
        by_cases h1 : a = u ∧ b = v
        · simpa only [ite_eq_left h1,one_mul] using
            (le_add_of_nonneg_right (ite_nonneg hN le_rfl) :
              S b c*S c d*S d a ≤ _ + (if a = v ∧ b = u then S b c*S c d*S d a else 0))
        · simp only [ite_eq_right h1,zero_add]
          by_cases h2 : a = v ∧ b = u
          · simp only [ite_eq_left h2,one_mul,le_refl]
          · simp only [ite_eq_right h2,zero_mul,le_refl]
      · rw [ite_eq_right hd]
        exact add_nonneg (ite_nonneg hN le_rfl) (ite_nonneg hN le_rfl)
    _ = walk3Entry S u v+walk3Entry S v u := by
      simp_rw [Finset.sum_add_distrib,ite_and,Finset.sum_ite_irrel,Finset.sum_const_zero]
      simp [walk3Entry,add_comm]

theorem one_edit_signed_c4_lipschitz
    (B C S : V → V → ℝ) (u v : V) (hS : ∀ a b, 0 ≤ S a b)
    (hB : ∀ a b, |B a b| ≤ S a b) (hC : ∀ a b, |C a b| ≤ S a b)
    (hChange : ∀ a b, |B a b-C a b| ≤ wrapRimIndicator u v a b) :
    |signedC4 B-signedC4 C| ≤ (walk3Entry S u v+walk3Entry S v u)/2 := by
  let f := c4FirstRimEnvelope S u v
  have hTerm (y₁ y₂ y₃ w₁ : ℝ) {z₀ z₁ z₂ z₃ : ℝ}
      (h₁ : |y₁| ≤ z₁) (h₂ : |y₂| ≤ z₂) (h₃ : |y₃| ≤ z₃) (hw : |w₁| ≤ z₀) :
      |w₁*y₁*y₂*y₃| ≤ z₀*(z₁*z₂*z₃) := by
    simp only [abs_mul]
    rw [←mul_assoc,←mul_assoc]
    exact mul_le_mul
      (mul_le_mul (mul_le_mul hw h₁ (abs_nonneg _) ((abs_nonneg _).trans hw))
        h₂ (abs_nonneg _) (mul_nonneg ((abs_nonneg _).trans hw) ((abs_nonneg _).trans h₁)))
      h₃ (abs_nonneg _) (mul_nonneg (mul_nonneg ((abs_nonneg _).trans hw) ((abs_nonneg _).trans h₁))
        ((abs_nonneg _).trans h₂))
  have hPoint (a b c d : V) :
      |cycleWeight B a b c d-cycleWeight C a b c d| ≤ rots4 f a b c d := by
    let X := (B a b-C a b)*B b c*B c d*B d a
    let Y := C a b*(B b c-C b c)*B c d*B d a
    let Z := C a b*C b c*(B c d-C c d)*B d a
    let U := C a b*C b c*C c d*(B d a-C d a)
    have hX : |X| ≤ f a b c d :=
      hTerm _ _ _ _ (hB b c) (hB c d) (hB d a) (hChange a b)
    have hY : |Y| ≤ f b c d a := by
      dsimp [Y]
      rw [show C a b*(B b c-C b c)*B c d*B d a =
        (B b c-C b c)*B c d*B d a*C a b by ring]
      exact hTerm _ _ _ _ (hB c d) (hB d a) (hC a b) (hChange b c)
    have hZ : |Z| ≤ f c d a b := by
      dsimp [Z]
      rw [show C a b*C b c*(B c d-C c d)*B d a =
        (B c d-C c d)*B d a*C a b*C b c by ring]
      exact hTerm _ _ _ _ (hB d a) (hC a b) (hC b c) (hChange c d)
    have hU : |U| ≤ f d a b c := by
      dsimp [U]
      rw [show C a b*C b c*C c d*(B d a-C d a) =
        (B d a-C d a)*C a b*C b c*C c d by ring]
      exact hTerm _ _ _ _ (hC a b) (hC b c) (hC c d) (hChange d a)
    rw [show cycleWeight B a b c d-cycleWeight C a b c d = X+Y+Z+U by
      unfold cycleWeight X Y Z U
      ring]
    have hA := (abs_add_le (X+Y+Z) U).trans (add_le_add
      ((abs_add_le (X+Y) Z).trans (add_le_add (abs_add_le X Y) le_rfl)) le_rfl)
    exact hA.trans (add_le_add (add_le_add (add_le_add hX hY) hZ) hU)
  change |cycleFold (cycleWeight B)/8-cycleFold (cycleWeight C)/8| ≤ _
  rw [←sub_div,←cycleFold_sub,abs_div,abs_of_pos (by norm_num : (0:ℝ)<8)]
  have hFirst := first_rim_envelope_sum_le S hS u v
  have h := (cycleFold_abs (fun a b c d => cycleWeight B a b c d-cycleWeight C a b c d)).trans
    ((cycleFold_mono _ _ hPoint).trans_eq (cycleFold_rots4_def f))
  linarith

theorem walk3_entry_from_handoff_bounds
    (S : V → V → ℝ) (hS : ∀ a b, 0 ≤ S a b) (u v : V)
    (R K D C : ℝ) (hK : 0 ≤ K) (hD : 0 ≤ D)
    (hRow : ∑ a,S u a ≤ R) (hEntry : S u v ≤ C)
    (hOff : ∀ a, a ≠ v → ∑ b,S a b*S b v ≤ K)
    (hDiag : ∑ b,S v b*S b v ≤ D) :
    walk3Entry S u v ≤ R*K+C*D := by
  have hBound (a : V) : (∑ b,S a b*S b v) ≤ K+(if a=v then D else 0) := by
    by_cases h : a=v
    · subst a
      simpa using hDiag.trans (show D ≤ K+D by linarith)
    · simp [h,hOff a h]
  unfold walk3Entry
  calc
    _ = ∑ a, S u a*(∑ b,S a b*S b v) := by
      apply Finset.sum_congr rfl
      intro a _
      simp_rw [Finset.mul_sum,mul_assoc]
    _ ≤ ∑ a, S u a*(K+(if a=v then D else 0)) := Finset.sum_le_sum fun a _ =>
      mul_le_mul_of_nonneg_left (hBound a) (hS _ _)
    _ = (∑ a, S u a)*K+S u v*D := by
      simp_rw [mul_add,Finset.sum_add_distrib,←Finset.sum_mul]
      congr 1
      simp [mul_ite]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right hRow hK) (mul_le_mul_of_nonneg_right hEntry hD)

end
end JSP960.TrueFourCycle
