module

public import Response.Regular.SlotFactor
@[expose] public section

open Real Finset Matrix Response.Regular.Pivot Response.Regular.Mesh
open scoped Matrix
noncomputable section
namespace Response.Regular.Slot
variable {X A : Type} [Fintype X] [Fintype A] [DecidableEq A] {n d : ℕ}
    {f : X → Fin (n+1) → A × A} {H : A → A → ℝ} {o : A}
    {p : X → ℝ} {L : A → ℝ} {z q : ℝ} (g : Base f p H L z q)

def regular (f : X → Fin (n+1) → A × A) (p : X → ℝ) (H : A → A → ℝ) :=
  ∀ s ∈ Set.Icc (0:ℝ) n, (1-s • strip f p H).det ≠ 0

def constant (f : X → Fin (n+1) → A × A) (p : X → ℝ) (H : A → A → ℝ) :=
  (√((1-(n:ℝ) • strip f p H).det))⁻¹

include g

theorem regular_path (sym : ∀ a b, H a b = H b a) (l : Lone H o)
    (hn : 0 < n) (h : regular f p H) : RegularPath f p H o := by
  intro t ht
  rw [path_factor g sym l hn t]
  have z := ht.1
  refine mul_ne_zero (by positivity) (h _ ⟨by positivity,?_⟩)
  exact (mul_le_mul_of_nonneg_right ht.2 (by positivity : 0 ≤ (n:ℝ))).trans_eq (one_mul _)

theorem constant_eq (sym : ∀ a b, H a b = H b a) (l : Lone H o)
    (hn : 0 < n) (h : regular f p H) : amplitude f p H o = constant f p H := by
  rw [amplitude,path_factor g sym l hn,one_mul,one_add_one_eq_two,constant]
  have e := h n ⟨Nat.cast_nonneg _,le_rfl⟩
  rw [show (2:ℝ)/(2*(1-(n:ℝ) • strip f p H).det) = ((1-(n:ℝ) • strip f p H).det)⁻¹
    by field_simp, Real.sqrt_inv]

end Response.Regular.Slot
