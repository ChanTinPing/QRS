module

public import Response.Regular.ChannelHardStep
@[expose] public section

open Finset Matrix Response.Regular.Slot.Read
noncomputable section
namespace Response.Regular.Channel
variable {C : Type} [Fintype C] [DecidableEq C] {n d : ℕ} {p : ℝ}

def oneMiss (p : ℝ) (k n : ℕ) := Z p k n - Z p (k-1) n

theorem recurrences {k : ℕ} (hk : 2 ≤ k) (p : ℝ) (n : ℕ) :
    oneMiss p k (n+1) = (1-p)*oneMiss p k n + (k-1:ℝ)*p*twoMissing p k n ∧
    Y p k (n+1) = Y p k n - k*(k-1:ℝ)*p*twoMissing p k n := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_comm 2 m]
  have z (m t : ℕ) : Y p (m+1) t =
      Z p (m+1) t - ((m+1:ℕ):ℝ)*(Z p (m+1) t - Z p m t) := by
    rw [Y,Nat.add_sub_cancel,Z,Z]
    ring
  unfold oneMiss twoMissing
  simp only [show m+2-1=m+1 by omega,show m+2-2=m by omega,z,step]
  push_cast
  constructor <;> ring

def beta (p : ℝ) (k n : ℕ) := (p+(1-k*p)*rare p k n)/(1-p)
def gamma (p : ℝ) (k n : ℕ) := p*(1-((k:ℝ)-1)*rare p k n)

omit [DecidableEq C] in
theorem beta_identity (g : FixedInput C (n+1) p) :
    (oneMiss p (Fintype.card C) n + twoMissing p (Fintype.card C) n) /
      Z p (Fintype.card C) (n+1) = beta p (Fintype.card C) n := by
  have e := (recurrences g.many p n).1
  have a : oneMiss p (Fintype.card C) (n+1) =
      Z p (Fintype.card C) (n+1)*p :=
    fixed_hard (by have := g.many; omega) g.equation
  rw [a] at e
  have hp := sub_pos.mpr (Low.limits g).2.1
  have hz := g.norm
  unfold beta rare
  field_simp
  linarith only [e]

omit [DecidableEq C] in
theorem gamma_identity (g : FixedInput C (n+1) p) :
    p * (Y p (Fintype.card C) n - ((Fintype.card C:ℝ)-1)*twoMissing p (Fintype.card C) n) /
      (Z p (Fintype.card C) (n+1) * plantedLetter C p none) =
        gamma p (Fintype.card C) n := by
  have e := (recurrences g.many p n).2
  rw [← g.equation] at e
  have h : 0 < 1-(Fintype.card C:ℝ)*p := g.letter none
  have hz := g.norm
  unfold gamma rare
  rw [plantedLetter, div_eq_iff (mul_pos hz h).ne']
  field_simp
  linarith only [congrArg (p * ·) e]

end Response.Regular.Channel
