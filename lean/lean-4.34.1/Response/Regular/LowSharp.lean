module

public import Response.Regular.LowDiagonal
@[expose] public section

open Real Finset Filter Topology MeasureTheory Response.Regular.Pivot
open Response.Regular.Mesh
open scoped Classical
noncomputable section
namespace Response.Regular.Low

variable {C : Type} [Fintype C] [DecidableEq C] {n r : ℕ} {p η : ℝ} (g : FixedInput C n p)

def mass (B : Chart r (wordPorts (C:=C) (d:=n)) (reference p)) :=
  prefactor (n+1) (pairedLaw (C:=C) (d:=n+1) p) (reference (C:=C) p) *
    ∫ x, exp (form wordPorts (pairedLaw p) (reference p) (B.tangent x))

include g in
theorem sharp (lo : LowOverlap C n p η) (size : 3 ≤ Fintype.card C)
    (room : 2*Fintype.card C ≤ n)
    (B : Chart r (wordPorts (C:=C) (d:=n)) (reference p))
    (stable : B.Stable (pairedLaw p)) {A : ℝ} (h : mass B < A) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ N : ℕ in atTop, ∀ m : ℕ, N*(n+1) = m*2 →
      ∀ t : ℝ, 0 < t → t ≤ r → majorant C n m N p η t A := by
  let R := 2*rate (Fintype.card C) (n+1) p
  let f := fun (N m : ℕ) (u : ℝ) => central C n m N p u / exp (N*R)
  obtain ⟨ε,pos,bound⟩ := diagonal (d:=n) f h (fun N m hn hm eq large =>
    (Mesh.double g size room).local_limit B stable hn hm (Eventually.of_forall eq)
      tendsto_one_div_add_atTop_nhds_zero_nat large)
  obtain ⟨r,hr,tails⟩ := tail g lo pos
  refine ⟨r,hr,?_⟩
  filter_upwards [tails,bound] with N pay lim
  intro m e t ht tr V E _ _ _ _ φ w s hv he ok
  exact (pay m t ht tr φ w s hv he ok).trans (lim m e)

end Response.Regular.Low
