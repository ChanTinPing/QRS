module

public import Response.Regular.ChannelRows
public import Response.Regular.ChannelMarker
@[expose] public section

open Finset Matrix Response.Regular.Slot.Read
noncomputable section
namespace Response.Regular.Channel
variable {C : Type} [Fintype C] [DecidableEq C] {n d : ℕ} {p : ℝ}

variable (g : FixedInput C (n+1) p)

theorem read_vector (v : Labels C → ℝ) (hv : ∀ i j, allowed i j → v (i,j) = v (none,j))
    (b : Labels C) (ok : allowed b.1 b.2) :
    v b = v (none,none) + ∑ i, base v i * marker i b := by
  obtain ⟨i,_|j⟩ := b
  · rw [hv i none ok]
    simp [marker]
  rw [hv i (some j) ok]
  simp [base,marker,mul_ite]

include g

theorem row_action (v : Labels C → ℝ) (hv : ∀ i j, allowed i j → v (i,j) = v (none,j))
    (a : Labels C) (ok : allowed a.1 a.2) :
    (Slot.step C (n+1) p *ᵥ v) a =
      v (none,none) + ∑ i, base v i * (Slot.step C (n+1) p *ᵥ marker i) a := by
  let K := Slot.step C (n+1) p
  have e (b : Labels C) : K a b * v b =
      K a b * v (none,none) + ∑ i, base v i * (K a b * marker i b) := by
    by_cases h : allowed b.1 b.2
    · conv_lhs => rw [read_vector v hv b h,mul_add,mul_sum]
      exact congrArg (_ + ·) (sum_congr rfl fun _ _ => by ring)
    simp [K,absent_column g a b h]
  change (∑ b, K a b * v b) = _
  simp only [e,sum_add_distrib,← sum_mul]
  have z : (∑ b, K a b) = 1 := row g a ok
  rw [z,one_mul,sum_comm]
  simp only [← mul_sum,Matrix.mulVec,dotProduct,K]

theorem root_action (v : Labels C → ℝ) (hv : ∀ i j, allowed i j → v (i,j) = v (none,j))
    (i : C) :
    base (Slot.reduced C (n+1) p *ᵥ v) i =
      (beta p (Fintype.card C) n - gamma p (Fintype.card C) n) * (∑ j, base v j) -
        beta p (Fintype.card C) n * base v i := by
  rw [base,subtract g _ (none,some i) trivial,subtract g _ (none,none) trivial,sub_sub_sub_cancel_right,
    row_action g v hv (none,some i) trivial,row_action g v hv (none,none) trivial]
  have e (j) : base v j * (Slot.step C (n+1) p *ᵥ marker j) (none,some i) =
      base v j * beta p (Fintype.card C) n -
        if i = j then base v i * beta p (Fintype.card C) n else 0 := by
    rw [marker_hard g none j i (by simp)]
    by_cases h : i = j
    · simp [h]
    simp [h,Ne.symm h]
  simp only [e,sum_sub_distrib,marker_soft g,← sum_mul,sum_ite_eq,mem_univ,↓reduceIte]
  ring

end Response.Regular.Channel
