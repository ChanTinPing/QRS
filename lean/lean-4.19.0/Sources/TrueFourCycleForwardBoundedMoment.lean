module

public import TrueFourCycleForwardOmissionRoster
@[expose] public section

/-! The bounded-excess cover controls a square moment, not only the
probability of a nonempty cascade. A named two-tip word pays for at
most nine ordered edge pairs, irrespective of its omission roster. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookJointSurvival
open MeasureTheory Set
open scoped BigOperators
noncomputable section

theorem bounded_forward_charged_second_moment
    {X E : Type*} [MeasurableSpace X] [Fintype E] [DecidableEq E]
    (ν : Measure X) [IsFiniteMeasure ν]
    (offers : Finset Offer) (pivot : Offer)
    (B cap b H : ℕ) (hRows : ∀ e,(incidence offers e).card≤B)
    (cert : (n : ℕ)→List (ForwardArm×Offer)→Finset (Fin n)→Set X)
    (charged : List (ForwardArm×Offer)→Finset (E×E))
    (pairEvent : (E×E)→Set X)
    (hCards : ∀ w,(charged w).card≤H)
    (hCover : ∀ p x,x∈pairEvent p → ∃ n≤cap,
      ∃ w∈forwardWordChoices offers n (pivot,pivot),∃ J∈forwardOmissionChoices n b,
        p∈charged w ∧ x∈cert n w J)
    (C s : ℝ) (hC : 1≤C) (hs : 0≤s)
    (hCert : ∀ n≤cap,∀ w∈forwardWordChoices offers n (pivot,pivot),
      ∀ J∈forwardOmissionChoices n b,(ν (cert n w J)).toReal≤C^J.card*s^n/(n.factorial:ℝ)) :
    (∑ p,(ν (pairEvent p)).toReal)≤
      (H:ℝ)*(((b+1:ℕ):ℝ)*((cap+1:ℕ):ℝ)^b*C^b*Real.exp (9*(B:ℝ)*s)) := by
  classical
  let W := fun n => forwardWordChoices offers n (pivot,pivot)
  let U := Finset.range (cap+1)
  let R := fun n => forwardOmissionChoices n b
  let E₀ (w : List (ForwardArm×Offer)) n := ⋃ J∈R n,cert n w J
  let part (p : E×E) n w := if p∈charged w then E₀ w n else ∅
  have hP (p : E×E) : (ν (pairEvent p)).toReal≤∑ n∈U,∑ w∈W n,(ν (part p n w)).toReal := by
    have hIncl : pairEvent p⊆⋃ n∈U, ⋃ w∈W n,part p n w := by
      intro x hx
      obtain ⟨n,hn,w,hw,J,hJ,hp,hx⟩ := hCover p x hx
      refine mem_iUnion.mpr ⟨n,mem_iUnion.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hn),
        mem_iUnion.mpr ⟨w,mem_iUnion.mpr ⟨hw,?_⟩⟩⟩⟩
      simp only [part,ite_eq_left hp]
      exact mem_iUnion.mpr ⟨J,mem_iUnion.mpr ⟨hJ,hx⟩⟩
    apply (ENNReal.toReal_mono (measure_ne_top ν _) (measure_mono hIncl)).trans
    apply (measureReal_biUnion_finset_le _ _).trans
    apply Finset.sum_le_sum
    intro n _
    exact measureReal_biUnion_finset_le _ _
  have hS (w : List (ForwardArm×Offer)) (n : ℕ) :
      ∑ p,(ν (part p n w)).toReal ≤ (H:ℝ)*(∑ J∈R n,(ν (cert n w J)).toReal) := by
    simp only [part,apply_ite,measure_empty,ENNReal.toReal_zero,←Finset.sum_filter]
    rw [show (Finset.univ : Finset (E×E)).filter (fun p => p∈charged w)=charged w by
      ext p; simp]
    simp only [Finset.sum_const,_root_.nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hCards w) ENNReal.toReal_nonneg).trans
      (mul_le_mul_of_nonneg_left (measureReal_biUnion_finset_le _ _) (by positivity))
  calc
    _ ≤ ∑ p,∑ n∈U,∑ w∈W n,(ν (part p n w)).toReal := Finset.sum_le_sum (fun p _ => hP p)
    _ = ∑ n∈U,∑ w∈W n,∑ p,(ν (part p n w)).toReal := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro n _
      rw [Finset.sum_comm]
    _ ≤ ∑ n∈U,∑ w∈W n,(H:ℝ)*(∑ J∈R n,(ν (cert n w J)).toReal) :=
      Finset.sum_le_sum (fun n _ => Finset.sum_le_sum (fun w _ => hS w n))
    _ = (H:ℝ)*(∑ n∈U,∑ w∈W n,∑ J∈R n,(ν (cert n w J)).toReal) := by
      simp only [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (forward_paid_sum_with_bounded_omissions ν offers pivot B cap b
      hRows C s hC hs cert hCert) (by positivity)

end
end JSP960.TrueFourCycle
