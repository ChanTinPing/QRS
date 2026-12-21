module

public import TrueFourCycleRestoreSingleGateScalar
public import TrueFourCycleLipschitz
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset JSP960.BookPrivateCavity.SameM
open scoped BigOperators Classical
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

def restoreTWeight (A : V→V→ℝ) (a b c : V) : ℝ := A a b*A b c*A a c

def restoreSingleAxis (A X : V→V→ℝ) (C : ℝ) (a b c d : V) : ℝ :=
  C*restoreTWeight A a b c*(X a d*X d c)

/-- Drop the forbidden fourth vertex before applying the Gram bound;
    the third vertex is subtracted exactly, and the two endpoints are zero. -/
theorem restore_single_axis_gram_exact (A X : V→V→ℝ) (C : ℝ)
    (hA : ∀ a,A a a=0) (hX : ∀ a,X a a=0) :
    cycleFold (restoreSingleAxis A X C) =
      ∑ a,∑ b,∑ c,C*restoreTWeight A a b c*(signedSquare X a c-X a b*X b c) := by
  unfold cycleFold
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
  by_cases hab : a=b
  · subst b
    simp [distinctCycle,restoreSingleAxis,restoreTWeight,hA]
  by_cases hac : a=c
  · subst c
    simp [distinctCycle,restoreSingleAxis,restoreTWeight,hA]
  by_cases hbc : b=c
  · subst c
    simp [distinctCycle,restoreSingleAxis,restoreTWeight,hA]
  have hD (d : V) : distinctCycle a b c d ↔ d∉({a,b,c}:Finset V) := by
    simp [distinctCycle,hab,hac,hbc,eq_comm,not_or]
  simp_rw [hD]
  let I : Finset V := {a,b,c}
  let W (d : V) := X a d*X d c
  change (∑ d,if d∉I then (C*restoreTWeight A a b c)*W d else 0)=_
  have hElem : (Finset.univ.filter (fun d : V=>d∉I))=(Finset.univ\I) := by
    ext d
    simp
  rw [←Finset.sum_filter,hElem,←Finset.mul_sum,
    restore_single_face_fourth_index X hX a b c hab hac hbc]

/-- Signed fold contraction, without a fourth-vertex absolute value.
    The estimate uses off-diagonal Gram entries only. -/
theorem restore_single_axis_gram_bound (A X : V→V→ℝ) (C ε τ : ℝ)
    (hA0 : ∀ a b,0≤A a b) (hA : ∀ a,A a a=0) (hX : ∀ a,X a a=0)
    (hGram : ∀ a c,a≠c → |signedSquare X a c|≤ε)
    (hPair : ∀ a b c,|X a b*X b c|≤τ) :
    |cycleFold (restoreSingleAxis A X C)| ≤
      |C| * (ε+τ)*(∑ a,∑ b,∑ c,restoreTWeight A a b c) := by
  rw [restore_single_axis_gram_exact A X C hA hX]
  have h (a b c : V) : |C*restoreTWeight A a b c*(signedSquare X a c-X a b*X b c)|≤
      (|C| * (ε+τ))*restoreTWeight A a b c := by
    by_cases hac : a=c
    · subst c
      simp [restoreTWeight,hA]
    have hT : 0≤restoreTWeight A a b c := mul_nonneg (mul_nonneg (hA0 a b) (hA0 b c)) (hA0 a c)
    rw [abs_mul,abs_mul,abs_of_nonneg hT]
    refine (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add (hGram a c hac) (hPair a b c)))
      (mul_nonneg (abs_nonneg C) hT)).trans_eq ?_
    ring
  calc
    _ ≤ ∑ a,∑ b,∑ c,|C*restoreTWeight A a b c*(signedSquare X a c-X a b*X b c)| :=
      (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ =>
        (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun b _ =>
          Finset.abs_sum_le_sum_abs _ _))
    _ ≤ ∑ a,∑ b,∑ c,(|C| * (ε+τ))*restoreTWeight A a b c :=
      sum_le_sum (fun a _=>sum_le_sum (fun b _=>sum_le_sum (fun c _=>h a b c)))
    _ = _ := by simp only [Finset.mul_sum]

/-- Ordered triangle mass on the actual prefix is at most a row-marginal
    times an off-diagonal physical codegree. No new stochastic input or
    completed fourth-walk estimate is required. -/
theorem restore_ordered_triangle_row_bound (A : V→V→ℝ) (W R : ℝ)
    (hA : ∀ a b,0≤A a b) (hDiag : ∀ a,A a a=0)
    (hCode : ∀ a c,a≠c → signedSquare A a c≤W)
    (hRow : ∀ a,(∑ c,A a c)≤R) (hW : 0≤W) :
    (∑ a,∑ b,∑ c,restoreTWeight A a b c)≤(Fintype.card V:ℝ)*W*R := by
  have hEq (a : V) : (∑ b,∑ c,restoreTWeight A a b c) =
      ∑ c,A a c*signedSquare A a c := by
    rw [Finset.sum_comm]
    apply sum_congr rfl
    intro c _
    unfold signedSquare
    rw [Finset.mul_sum]
    exact sum_congr rfl (fun b _=>by unfold restoreTWeight; ring)
  calc
    _ = ∑ a,∑ c,A a c*signedSquare A a c := sum_congr rfl (fun a _=>hEq a)
    _ ≤ ∑ a,∑ c,A a c*W := by
      refine sum_le_sum fun a _ => sum_le_sum fun c _ => ?_
      by_cases h : a=c
      · subst c; simp [hDiag]
      · exact mul_le_mul_of_nonneg_left (hCode a c h) (hA a c)
    _ = ∑ a,(∑ c,A a c)*W := by simp only [Finset.sum_mul]
    _ ≤ ∑ _ : V,R*W := sum_le_sum (fun a _=>mul_le_mul_of_nonneg_right (hRow a) hW)
    _ = _ := by simp [mul_comm R W,mul_assoc]

theorem restore_single_gate_four_axis_fold (f : V→V→V→V→ℝ) :
    cycleFold (fun a b c d=>f a b c d+f b c d a+f c d a b+f d a b c)=4*cycleFold f :=
  cycleFold_rots4 f

end
end JSP960.TrueFourCycle
