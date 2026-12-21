module

public import Response.Zigzag.Compare
@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace Response.Zigzag.Palm
variable {I Ω : Type} [Fintype Ω] {P : Palm I Ω}
  {s : Finset I} {d : I → I → ℝ} {f : Finset I → ℝ}

theorem lower (h : P.Bound s d (fun A => -f A)) (hs : ∀ i j, d i j = d j i) :
    Fintype.card Ω * P.iid s f - P.actual s f ≤ P.price s d := by
  have hu := h.compare hs
  simp only [actual,iid,mul_neg,sum_neg_distrib] at hu ⊢
  linarith

theorem two_sided (hs : ∀ i j, d i j = d j i)
    (h : ∀ i ∈ s, ∀ j ∈ s, j ≠ i → P.adj i j → ∀ A : Finset I, i ∉ A → j ∉ A →
      |inc f i (insert j A) - inc f i A| ≤ d i j) :
    |P.actual s f - Fintype.card Ω * P.iid s f| ≤ P.price s d := by
  have h1 : P.Bound s d f := fun i hi j hj hn ha A ha' hb' =>
    (abs_le.mp (h i hi j hj hn ha A ha' hb')).2
  have h2 : P.Bound s d (fun A => -f A) := by
    intro i hi j hj hn ha A ha' hb'
    have hh := (abs_le.mp (h i hi j hj hn ha A ha' hb')).1
    unfold inc at *
    linarith
  rw [abs_le]
  constructor <;> linarith [lower h2 hs,h1.compare hs]

theorem upper_zero (h : P.Bound s (fun _ _ => 0) f) :
    P.actual s f ≤ Fintype.card Ω * P.iid s f := by
  simpa [price] using h.compare (fun _ _ => rfl)
end Response.Zigzag.Palm
