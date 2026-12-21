module

public import Response.Regular.SlotRows
@[expose] public section

open Real Finset Matrix Response.Regular.Pivot Response.Regular.Mesh
open scoped Matrix
noncomputable section
namespace Response.Regular.Slot
variable {X A : Type} [Fintype X] [Fintype A] [DecidableEq A] {n d : ℕ}
    {f : X → Fin (n+1) → A × A} {H : A → A → ℝ} {o : A}
    {p : X → ℝ} {L : A → ℝ} {z q : ℝ} (g : Base f p H L z q)

include g

theorem stationary (sym : ∀ a b, H a b = H b a) (hn : 0 < n) (b : A × A) :
    (∑ a : A × A, H a.1 a.2 * transition f p H a b) = H b.1 b.2 := by
  let d := ((n+1:ℕ):ℝ)
  have e (a : A × A) :
      H a.1 a.2 * transition f p H a b = pairs f p b a.swap / (d*n) := by
    rw [transition,of_apply,symmetric f p b]
    by_cases h : H a.1 a.2 = 0
    · rw [absent g (a:=a.swap) (by rw [Prod.fst_swap,Prod.snd_swap,sym,h]) b,h]
      simp
    unfold d
    field_simp
  simp only [e,← sum_div]
  change (∑ a, pairs f p b ((Equiv.prodComm A A) a)) / (d*n) = _
  rw [Equiv.sum_comp (Equiv.prodComm A A) (pairs f p b),row g]
  unfold d
  field_simp

theorem stochastic (sym : ∀ a b, H a b = H b a) (hn : 0 < n) (a : A × A) :
    (∑ b, transition f p H a b) = if H a.1 a.2 = 0 then 0 else 1 := by
  simp only [transition,of_apply,← sum_div,row g,Prod.fst_swap,Prod.snd_swap,sym a.2 a.1]
  split
  next h => simp [h]
  next h => exact div_self (by positivity)

theorem left_fixed (sym : ∀ a b, H a b = H b a) (hn : 0 < n) :
    projector H * transition f p H = projector H := by
  ext a b
  rw [Matrix.mul_apply,projector]
  by_cases h : H a.1 a.2 = 0
  · simp [h]
  simp only [of_apply,h,↓reduceIte]
  exact stationary g sym hn b

theorem right_fixed (sym : ∀ a b, H a b = H b a) (hn : 0 < n) :
    transition f p H * projector H = projector H := by
  ext a b
  rw [Matrix.mul_apply]
  have e (w) : transition f p H a w * projector H w b = transition f p H a w * H b.1 b.2 := by
    by_cases h : H w.1 w.2 = 0
    · rw [transition,of_apply,symmetric f p a.swap,absent g h]
      simp
    simp [projector,h]
  simp only [e,← sum_mul,stochastic g sym hn]
  simp only [projector,of_apply,ite_mul,zero_mul,one_mul]

end Response.Regular.Slot
