module

public import Response.Regular.SlotRotate
@[expose] public section

open Real Finset Matrix Response.Regular.Pivot Response.Regular.Mesh
open scoped Matrix
noncomputable section
namespace Response.Regular.Slot
variable {X A : Type} [Fintype X] [Fintype A] [DecidableEq A] {n d : ℕ}
    {f : X → Fin (n+1) → A × A} {H : A → A → ℝ} {o : A}
    {p : X → ℝ} {L : A → ℝ} {z q : ℝ} (g : Base f p H L z q)

def baseline (d : ℕ) (H : A → A → ℝ) :=
  diagonal (fun a : A × A => d*H a.1 a.2)

def mass (H : A → A → ℝ) : Row H → ℝ
  | .inl none => 1
  | _ => 0

def extra (H : A → A → ℝ) : Matrix (Row H) (Row H) ℝ :=
  of fun i j => mass H i * mass H j

theorem single_sq {h : ℝ} (hh : 0 < h) :
    (√h)⁻¹ * (h * (√h)⁻¹) = 1 := by
  rw [← mul_assoc,mul_comm _ h,mul_assoc,← sq,inv_pow,sq_sqrt hh.le,mul_inv_cancel₀ hh.ne']

theorem double_sq {d h : ℝ} (hd : 0 < d) (hh : 0 < h) :
    let u := (√(2*d*h))⁻¹
    u * (d*h*u + d*h*u) = 1 := by
  intro u
  rw [← two_mul,← mul_assoc,← mul_assoc]
  have z := single_sq (mul_pos (mul_pos (by norm_num : (0:ℝ)<2) hd) hh)
  unfold u
  convert z using 1
  ring

theorem diagonal_ne (H : A → A → ℝ) (o : A) (i : Dir H) :
    edge H i ≠ (o,o) ∧ (edge H i).swap ≠ (o,o) := by
  constructor
  · intro e
    exact edge_ne H i i (by rw [e]; rfl)
  · intro e
    exact edge_ne H i i ((Prod.swap_swap _).symm.trans ((congrArg Prod.swap e).trans e.symm))

theorem rotate_cases (H : A → A → ℝ) (o : A) (d : ℕ) (i j : Dir H) :
    rotate d H o (.inl (some j)) (edge H i) = (if i = j then unit H d i else 0) ∧
    rotate d H o (.inl (some j)) (edge H i).swap = (if i = j then -unit H d i else 0) ∧
    rotate d H o (.inr (some j)) (edge H i) = (if i = j then unit H d i else 0) ∧
    rotate d H o (.inr (some j)) (edge H i).swap = (if i = j then unit H d i else 0) := by
  have a : ((edge H i).swap = (edge H j).swap) ↔ i = j := by
    constructor
    · intro h
      exact edge_inj H (by simpa using congrArg Prod.swap h)
    · rintro rfl; rfl
  by_cases e : i = j
  · subst j
    simp [rotate,edge_ne H i i,Ne.symm (edge_ne H i i)]
  simp [rotate,edge_ne H i j,Ne.symm (edge_ne H j i),a,(edge_inj H).eq_iff,e]

end Response.Regular.Slot
