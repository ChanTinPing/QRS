module

public import Response.SATModel.Multiply
@[expose] public section

/-!
# The compound-Poisson product is Lipschitz in the warning Gram norm

There are exactly n possible replacements conditional on the Poisson
count n. Test finite signed packets and average the cost before taking
the dual norm. No uniform truncation of the number of warnings is used.
-/

noncomputable section
namespace Response.SATModel.Field
open MeasureTheory Real
open ER (Law UnitInterval)
open scoped RealInnerProductSpace

variable {P Q : Law} {d : ℝ}

theorem Alive.word (hp : Alive P) (n : ℕ) : Alive (word P n) := by
  induction n with
  | zero =>
    refine ⟨?_,(word_inverse hp 0).1⟩
    simp [Field.word,SAT.fullValue]
  | succ n ih => exact ih.product hp

theorem word_near (hp : Alive P) (hq : Alive Q) (n : ℕ) :
    ‖spectrum (word P n)-spectrum (word Q n)‖ ≤ (n:ℝ)*‖spectrum P-spectrum Q‖ := by
  induction n with
  | zero => simp [word]
  | succ n ih =>
    rw [word,word,Nat.cast_succ,add_mul,one_mul]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (spectrum
      (SAT.pushScalar SAT.mult_cont (word Q n) P)) _).trans (add_le_add ?_ ?_)
    · exact (Packet.mix_near (hp.word n) (hq.word n) hp).trans ih
    · rw [mult_commute (word Q n) P,mult_commute (word Q n) Q]
      exact Packet.mix_near hp hq (hq.word n)

theorem arm_dual (hp : Alive P) (hd : 0 ≤ d) (x : Packet.Sample) :
    HasSum (fun n => ER.poissonMass d n * ⟪Bridge.combine atom x,spectrum (word P n)⟫)
      ⟪Bridge.combine atom x,spectrum (arm d P)⟫ := by
  have h := SAT.poisson_sum d (word P) (f := Packet.slice x)
    (Packet.int_slice x measurable_id)
  rw [max_eq_left hd] at h
  rw [Packet.slice_spec x (hp.compound hd)]
  apply h.congr_fun
  intro n
  rw [Packet.slice_spec x (hp.word n)]

theorem arm_near (hp : Alive P) (hq : Alive Q) (hd : 0 ≤ d) :
    ‖spectrum (arm d P)-spectrum (arm d Q)‖ ≤ d*‖spectrum P-spectrum Q‖ := by
  apply Packet.bound (by positivity)
  intro x
  rw [inner_sub_right]
  refine hasSum_le (fun n => ?_) ((arm_dual hp hd x).sub (arm_dual hq hd x))
    (((ER.mass_mean hd).mul_right ‖spectrum P-spectrum Q‖).mul_left ‖Bridge.combine atom x‖)
  rw [←mul_sub,←inner_sub_right]
  refine (mul_le_mul_of_nonneg_left ((le_trans (le_abs_self _) (abs_real_inner_le_norm _ _)).trans
    (mul_le_mul_of_nonneg_left (word_near hp hq n) (norm_nonneg _)))
    (ER.mass_nonneg hd n)).trans_eq ?_
  ring

#print axioms arm_near
end Response.SATModel.Field
