module

public import CriticalQueryTrueResidualForestHostOrdinaryMix
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset
noncomputable section
variable {X : Type*}

/-- Exact signed transfer: stationary constant-mode removal differs from
ordinary mean-edge centering by two explicit rank-one degree terms. -/
theorem forest_host_signed_center (H : Finset X) (A : X→X→ℝ) (D : ℝ)
    (hD : D ≠ 0) (hN : (H.card : ℝ) ≠ 0)
    (hav : ∑ y ∈ H,forestHostDegree H A y = (H.card:ℝ)*D)
    (x y : X) (hd : forestHostDegree H A x ≠ 0) :
    forestHostTransition H A x y - forestHostStationary H A y =
      D / forestHostDegree H A x *
        ((A x y/D-1/(H.card:ℝ)) +
         ((1-forestHostDegree H A x/D) +
          forestHostDegree H A x/D*(1-forestHostDegree H A y/D))/(H.card:ℝ)) := by
  unfold forestHostTransition forestHostStationary
  rw [hav]
  field_simp [hD,hN,hd]
  ring

/-- For weighted-zero scores, the constant mode against the *uniform*
measure is exactly a degree correction, rather than an additional eigenmode. -/
theorem forest_host_uniform_mean_of_weighted_zero (H : Finset X) (A : X→X→ℝ)
    (D : ℝ) (f : X → ℝ)
    (hZ : (∑ y ∈ H, forestHostDegree H A y) ≠ 0)
    (hf : forestExpect H (forestHostStationary H A) f = 0) :
    (∑ x ∈ H, f x) = ∑ x ∈ H, (1-forestHostDegree H A x/D)*f x := by
  let Z := ∑ y ∈ H, forestHostDegree H A y
  have he : (∑ x ∈ H,forestHostDegree H A x*f x)/Z = 0 := by
    rw [sum_div]
    have he : (∑ x ∈ H,(forestHostDegree H A x * f x)/Z) =
        forestExpect H (forestHostStationary H A) f := by
      unfold forestExpect forestHostStationary
      exact sum_congr rfl (fun x _=>by change _ = forestHostDegree H A x/Z*f x; ring)
    rw [he,hf]
  have hzero := (div_eq_zero_iff.mp he).resolve_right hZ
  simp only [sub_mul,one_mul,sum_sub_distrib]
  have hs : (∑ x ∈ H,forestHostDegree H A x/D*f x) = 0 := by
    rw [← hzero]
    calc
      _ = (∑ x ∈ H,forestHostDegree H A x*f x)/D := by
        rw [sum_div]
        exact sum_congr rfl (fun x _=>by ring)
      _ = _ := by rw [hzero,zero_div]
  rw [hs,sub_zero]

end
end JSP960.CriticalQuery.FixedSample
