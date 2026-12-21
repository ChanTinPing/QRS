module

public import Response.Regular.SlotProjection
public import Response.Regular.SlotProduct
@[expose] public section

open Real Finset Matrix Response.Regular.Pivot Response.Regular.Mesh
open scoped Matrix Kronecker
noncomputable section
namespace Response.Regular.Slot
variable {X A : Type} [Fintype X] [Fintype A] [DecidableEq A] {n d : ℕ}
    {f : X → Fin (n+1) → A × A} {H : A → A → ℝ} {o : A}
    {p : X → ℝ} {L : A → ℝ} {z q : ℝ} (g : Base f p H L z q)

variable {C : Type} [Fintype C] [DecidableEq C] {r : ℝ} (a : FixedInput C n r)

def reduced (C : Type) [Fintype C] [DecidableEq C] (n : ℕ) (r : ℝ) :=
  step C n r - limitRow C n r

def firstDet (C : Type) [Fintype C] [DecidableEq C] (n : ℕ) (r s : ℝ) :=
  (1-s • reduced C n r).det

def squareDet (C : Type) [Fintype C] [DecidableEq C] (n : ℕ) (r s : ℝ) :=
  (1-s • (reduced C n r ⊗ₖ reduced C n r)).det

include a
theorem double_det (hn : 0 < n) (s : ℝ) :
    (1-s • strip (wordPorts (d:=n) (C:=C)) (pairedLaw r) (Low.reference r)).det =
      firstDet C n r s ^ 2 * squareDet C n r s := by
  obtain ⟨U,V,prod,uv⟩ := normalized_column _ (live_total (single_base a))
  have v := vanish (single_base a) (head_reversal a.equation a.norm) hn
  rw [strip,tensor_step a hn,tensor_limitRow a]
  change (1-s • (step C n r ⊗ₖ step C n r - limitRow C n r ⊗ₖ limitRow C n r).submatrix (interchange C) (interchange C)).det = _
  rw [reindex]
  exact pair_factor (step C n r) (limitRow C n r) U V prod uv v.1 v.2 s

def safe (C : Type) [Fintype C] [DecidableEq C] (n : ℕ) (r : ℝ) :=
  ∀ s ∈ Set.Icc (0:ℝ) n, firstDet C n r s ≠ 0 ∧ squareDet C n r s ≠ 0

theorem admissible (hn : 0 < n) (h : safe C n r) :
    regular (wordPorts (d:=n) (C:=C)) (pairedLaw r) (Low.reference r) := by
  intro s hs
  rw [double_det a hn s]
  exact mul_ne_zero (pow_ne_zero _ (h s hs).1) (h s hs).2

end Response.Regular.Slot
