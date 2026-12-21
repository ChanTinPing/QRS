module

public import Response.Zigzag.Two
public import Response.Zigzag.Logs
public import Response.Zigzag.Smooth
@[expose] public section
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Packing
open Palm
variable {I Ω : Type} [Fintype I] [Fintype Ω] {P : Palm I Ω} {w : Finset I → ℝ}
  {ψ g : ℝ → ℝ} {K L : ℝ}

theorem loss (h : Packing P w) (s : Finset I) :
    P.actual s (value w) ≤ Fintype.card Ω * P.iid s (value w) :=
  upper_zero (h.bound s)

theorem compare (h : Packing P w) (s : Finset I) (D : I → ℝ)
    (hd : ∀ i ∈ s, ∀ A, i ∉ A → inc (value w) i A ≤ D i)
    (hψ : ∀ x, HasDerivAt ψ (g x) x) (hk : ∀ x, |g x| ≤ K)
    (hl : ∀ x y, |g x - g y| ≤ L * |x-y|) (hl' : 0 ≤ L) :
    |P.actual s (ψ ∘ value w) - Fintype.card Ω * P.iid s (ψ ∘ value w)| ≤
      P.price s (fun i j => (K+L) * D i * D j) := by
  apply two_sided (fun _ _ => by ring)
  intro i hi j hj hn ha A ha' hb'
  let u := value w A
  let a := inc (value w) i A
  let b := inc (value w) j A
  let c := value w (insert i (insert j A)) - u
  have hp : 0 ≤ a := sub_nonneg.mpr (h.increasing (subset_insert _ _))
  have hq : 0 ≤ b := sub_nonneg.mpr (h.increasing (subset_insert _ _))
  have he : 0 ≤ a+b-c ∧ a+b-c ≤ a*b := by
    rw [show a+b-c = inc (value w) i A - inc (value w) i (insert j A) by
      unfold a b c u inc; ring]
    exact h.deficit hn ha ha' hb'
  have hu := smooth hψ hk hl u a b c hp hq he
  have ht : 0 ≤ K+L := add_nonneg ((abs_nonneg _).trans (hk 0)) hl'
  have hv := hu.trans (mul_le_mul (mul_le_mul_of_nonneg_left (hd i hi A ha') ht)
    (hd j hj A hb') hq (mul_nonneg ht (hp.trans (hd i hi A ha'))))
  simpa only [Function.comp_apply,u,c,a,b,inc,add_sub_cancel] using hv
end Response.Zigzag.Packing
