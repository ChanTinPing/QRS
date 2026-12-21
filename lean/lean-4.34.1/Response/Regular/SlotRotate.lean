module

public import Response.Regular.MeshEndpoint
@[expose] public section

open Real Finset Matrix Response.Regular.Pivot Response.Regular.Mesh
open scoped Matrix
noncomputable section
namespace Response.Regular.Slot
variable {X A : Type} [Fintype X] [Fintype A] [DecidableEq A] {n d : ℕ}
    {f : X → Fin (n+1) → A × A} {H : A → A → ℝ} {o : A}
    {p : X → ℝ} {L : A → ℝ} {z q : ℝ} (g : Base f p H L z q)

abbrev Row (H : A → A → ℝ) := Option (Dir H) ⊕ Option (Dir H)

def rotate (d : ℕ) (H : A → A → ℝ) (o : A) : Matrix (Row H) (A × A) ℝ :=
  of fun i a => match i with
  | .inl none => 0
  | .inl (some j) =>
    unit H d j * ((if a = edge H j then 1 else 0) - (if a = (edge H j).swap then 1 else 0))
  | .inr none => (√(d * H o o))⁻¹ * (if a = (o,o) then 1 else 0)
  | .inr (some j) =>
    unit H d j * ((if a = edge H j then 1 else 0) + (if a = (edge H j).swap then 1 else 0))

def anchor (H : A → A → ℝ) (X : Type) : Matrix (Row H) X ℝ :=
  of fun i _ => match i with
  | .inl none => 1
  | _ => 0

def raw (f : X → Fin (n+1) → A × A) (H : A → A → ℝ) : Matrix (A × A) X ℝ :=
  of fun a x => Mesh.centred f H x a

omit [Fintype X] in
theorem apply_rotate (C : Matrix (A × A) X ℝ) (i : Row H) (x : X) :
    (rotate d H o * C) i x = match i with
    | .inl none => 0
    | .inl (some j) => unit H d j * (C (edge H j) x - C (edge H j).swap x)
    | .inr none => (√(d * H o o))⁻¹ * C (o,o) x
    | .inr (some j) => unit H d j * (C (edge H j) x + C (edge H j).swap x) := by
  rcases i with (_|_)|(_|_) <;>
    simp [Matrix.mul_apply,rotate,mul_assoc,sub_mul,add_mul,ite_mul,sum_add_distrib,
      sum_sub_distrib,← mul_sum]

omit [Fintype X] in
theorem actual (f : X → Fin (n+1) → A × A) (sym : ∀ a b, H a b = H b a) (o : A) :
    Split.stack (minus f H) (plus f H o) =
      rotate (n+1) H o * raw f H + anchor H X := by
  ext i x
  rw [Matrix.add_apply,apply_rotate]
  rcases i with (_|j)|(_|j)
  · change minus f H none x = 0+1
    simp [minus,weights,column]
  · change minus f H (some j) x = unit H (n+1) j *
      (raw f H (edge H j) x - raw f H (edge H j).swap x) + 0
    simp [minus,weights,column,portDiff,Chart.counts,raw,Mesh.centred,
      sym (edge H j).2 (edge H j).1]
  · exact (add_zero _).symm
  · exact (add_zero _).symm

end Response.Regular.Slot
