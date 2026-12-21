module

public import Response.Overlap.MatrixRate
public import Response.Overlap.SelectBand
@[expose] public section
open Finset Real
noncomputable section
namespace Response.Overlap
variable {I : Type} [Fintype I] {x : I → I → ℝ} {k d δ : ℝ}

theorem gap (H : Window k d) (h : Bistochastic x) (hk : k = Fintype.card I)
    (hδ : 0 < δ) (hu : δ ≤ 0.001) (ht : 100*exp 2*δ ≤ 0.05)
    (hb : 512 ≤ δ^2*log k)
    (hl : ∃ i j, δ ≤ x i j) (hr : ∃ i, ∀ j, x i j ≤ 1-δ) :
    (∑ i, G k d (x i))/k ≤ -0.4/k := by
  have B := H.band hδ hu ht hb
  have hp : 2 < k := by linarith [H.size]
  refine div_le_div_of_nonneg_right ?_ (by linarith)
  exact matrix H B h hk _ (fun i =>
    allow ⟨hk,h.nn i,h.row i⟩ hp B.slack δ) hl hr

theorem perturbed (H : Window k d) (h : Bistochastic x) (hk : k = Fintype.card I)
    (hδ : 0 < δ) (hu : δ ≤ 0.001) (ht : 100*exp 2*δ ≤ 0.05)
    (hb : 512 ≤ δ^2*log k)
    (hl : ∃ i j, δ ≤ x i j) (hr : ∃ i, ∀ j, x i j ≤ 1-δ)
    (r : I → ℝ) (ha : ∀ i, Allow k d δ (δ/8) (x i) (r i)) :
    (∑ i, r i)/k ≤ -0.4/k :=
  div_le_div_of_nonneg_right (matrix H (H.band hδ hu ht hb) h hk r ha hl hr)
    (by linarith [H.size])
end Response.Overlap
