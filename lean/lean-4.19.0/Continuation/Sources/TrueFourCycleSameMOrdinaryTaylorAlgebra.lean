module

public import TrueFourCycleLipschitz
public import TrueFourCyclePrefixSignedGradient
@[expose] public section

/-! Source-only deterministic one- and two-edit C4 expansion, keeping
the distinct-vertex filter throughout. The existing repeated-diagonal
convex bound is not used for a single private-predictor jump. -/
namespace JSP960.TrueFourCycle
open Finset JSP960.BookPrivateCavity.SameM
open scoped Classical BigOperators
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

def ordinaryC4PairAdjacent (D S : V → V → ℝ) (a b c d : V) :=
  D a b*D b c*(S c d*S d a)

def ordinaryC4PairOpposite (D S : V → V → ℝ) (a b c d : V) :=
  D a b*D c d*(S b c*S d a)

def ordinaryC4Marked (A E : V → V → ℝ) (a b c d : V) :=
  E a b*A b c*A c d*A d a

omit [Fintype V] [DecidableEq V] in
theorem ordinaryC4_pointwise_second (A B S : V → V → ℝ)
    (hA : ∀ i j, |A i j|≤S i j) (hB : ∀ i j, |B i j|≤S i j)
    (a b c d : V) :
    let E := fun i j=>B i j-A i j
    let D := fun i j=>|E i j|
    |cycleWeight B a b c d-cycleWeight A a b c d-rots4 (ordinaryC4Marked A E) a b c d| ≤
      rots4 (ordinaryC4PairAdjacent D S) a b c d +
      ordinaryC4PairOpposite D S a b c d + ordinaryC4PairOpposite D S b c d a := by
  intro E D
  let x₁ := E a b*E b c*(B c d*B d a)
  let x₂ := E a b*E c d*(A b c*B d a)
  let x₃ := E d a*E a b*(A b c*A c d)
  let x₄ := E b c*E c d*(A a b*B d a)
  let x₅ := E b c*E d a*(A a b*A c d)
  let x₆ := E c d*E d a*(A a b*A b c)
  let y₁ := ordinaryC4PairAdjacent D S a b c d
  let y₂ := ordinaryC4PairOpposite D S a b c d
  let y₃ := ordinaryC4PairAdjacent D S d a b c
  let y₄ := ordinaryC4PairAdjacent D S b c d a
  let y₅ := ordinaryC4PairOpposite D S b c d a
  let y₆ := ordinaryC4PairAdjacent D S c d a b
  have hProduct (e f x y U W : ℝ) (hX : |x|≤U) (hY : |y|≤W) :
      |e*f*(x*y)|≤|e| * |f| * (U*W) := by
    rw [abs_mul (e*f) (x*y),abs_mul e f,abs_mul x y]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul hX hY (abs_nonneg _) ((abs_nonneg _).trans hX))
      (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  have h₁ : |x₁|≤y₁ := hProduct _ _ _ _ _ _ (hB c d) (hB d a)
  have h₂ : |x₂|≤y₂ := hProduct _ _ _ _ _ _ (hA b c) (hB d a)
  have h₃ : |x₃|≤y₃ := hProduct _ _ _ _ _ _ (hA b c) (hA c d)
  have h₄ : |x₄|≤y₄ := by
    have H := hProduct (E b c) (E c d) (B d a) (A a b) (S d a) (S a b) (hB d a) (hA a b)
    simpa only [x₄,y₄,ordinaryC4PairAdjacent,mul_comm (A a b) (B d a)] using H
  have h₅ : |x₅|≤y₅ := by
    have H := hProduct (E b c) (E d a) (A c d) (A a b) (S c d) (S a b) (hA c d) (hA a b)
    simpa only [x₅,y₅,ordinaryC4PairOpposite,mul_comm (A a b) (A c d)] using H
  have h₆ : |x₆|≤y₆ := hProduct _ _ _ _ _ _ (hA a b) (hA b c)
  have hEq : cycleWeight B a b c d-cycleWeight A a b c d-
      rots4 (ordinaryC4Marked A E) a b c d = x₁+x₂+x₃+x₄+x₅+x₆ := by
    unfold cycleWeight rots4 rotateF ordinaryC4Marked x₁ x₂ x₃ x₄ x₅ x₆ E
    ring
  have hSum : |x₁+x₂+x₃+x₄+x₅+x₆|≤y₁+y₂+y₃+y₄+y₅+y₆ := by
    exact (abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add
        ((abs_add_le _ _).trans (add_le_add
          ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h₁ h₂)) h₃)) h₄)) h₅)) h₆)
  rw [hEq]
  apply hSum.trans_eq
  unfold y₁ y₂ y₃ y₄ y₅ y₆ rots4 rotateF
  ring

/-- Same ordered coefficient as the true native signed field. The final
one half is exclusively the 4 rotations / 8 directed-walk convention. -/
theorem ordinaryC4_marked_gradient (A E : V → V → ℝ) (hE : ∀ i,E i i=0) :
    cycleFold (ordinaryC4Marked A E) =
      ∑ a,∑ b,E a b * signedGradient A b a := by
  unfold cycleFold
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  by_cases h : a=b
  · subst b
    simp [distinctCycle,hE]
  · unfold signedGradient
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro c _
    apply Finset.sum_congr rfl
    intro d _
    have hDistinct : distinctCycle a b c d ↔ c≠b ∧ c≠a ∧ d≠b ∧ d≠a ∧ c≠d := by
      unfold distinctCycle
      rw [ne_comm (a:=a) (b:=c),ne_comm (a:=a) (b:=d),
        ne_comm (a:=b) (b:=c),ne_comm (a:=b) (b:=d)]
      tauto
    simp [hDistinct,ordinaryC4Marked,mul_ite,mul_assoc]

theorem ordinaryC4_signed_fold (A B S : V → V → ℝ)
    (hA : ∀ i j, |A i j|≤S i j) (hB : ∀ i j, |B i j|≤S i j)
    (hDiag : ∀ i,B i i-A i i=0) :
    let E := fun i j=>B i j-A i j
    let D := fun i j=>|E i j|
    |8*(signedC4 B-signedC4 A)-4*(∑ a,∑ b,E a b*signedGradient A b a)|≤
      4*cycleFold (ordinaryC4PairAdjacent D S)+2*cycleFold (ordinaryC4PairOpposite D S) := by
  intro E D
  let f := ordinaryC4Marked A E
  let g := ordinaryC4PairAdjacent D S
  let h := ordinaryC4PairOpposite D S
  let R (a b c d : V) := cycleWeight B a b c d-cycleWeight A a b c d-rots4 f a b c d
  have hR : cycleFold R =
      8*(signedC4 B-signedC4 A)-4*(∑ a,∑ b,E a b*signedGradient A b a) := by
    unfold R
    rw [cycleFold_sub,cycleFold_sub,cycleFold_rots4_def,ordinaryC4_marked_gradient A E hDiag]
    change cycleFold (cycleWeight B)-cycleFold (cycleWeight A)-_ =
      8*(cycleFold (cycleWeight B)/8-cycleFold (cycleWeight A)/8)-_
    ring
  have hUpper : cycleFold (fun a b c d=>rots4 g a b c d+h a b c d+h b c d a) =
      4*cycleFold g+2*cycleFold h := by
    rw [cycleFold_add,cycleFold_add,cycleFold_rots4_def g,cycleFold_rotate h]
    ring
  rw [←hR,←hUpper]
  exact (cycleFold_abs R).trans (cycleFold_mono _ _ (ordinaryC4_pointwise_second A B S hA hB))

#print axioms ordinaryC4_marked_gradient
#print axioms ordinaryC4_signed_fold
end
end JSP960.TrueFourCycle
