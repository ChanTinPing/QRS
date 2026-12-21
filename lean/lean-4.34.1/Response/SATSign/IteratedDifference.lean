module

public import Response.SATSign.RepeatedRolle
public import Mathlib.Analysis.Calculus.Deriv.Add
@[expose] public section

namespace Response.SATSign
open Set Filter

/-- Differentiate a difference on an open neighborhood. Openness, not
pointwise equality at the nodes, permits replacing lower iterates. -/
theorem iterate_deriv_sub_on {s : Set ℝ} (hs : IsOpen s) (n : ℕ) (f g : ℝ → ℝ)
    (hf : ∀ k<n, DifferentiableOn ℝ ((deriv^[k]) f) s)
    (hg : ∀ k<n, DifferentiableOn ℝ ((deriv^[k]) g) s) :
    EqOn ((deriv^[n]) (fun x => f x-g x))
      (fun x => ((deriv^[n]) f) x-((deriv^[n]) g) x) s := by
  induction n with
  | zero => simp [Set.EqOn]
  | succ n ih =>
    have he := ih (fun k hk => hf k (by omega)) (fun k hk => hg k (by omega))
    intro x hx
    have hh : ((deriv^[n]) (fun x => f x-g x)) =ᶠ[nhds x]
        (fun x => ((deriv^[n]) f) x-((deriv^[n]) g) x) :=
      (show ∀ᶠ y in nhds x, y∈s from hs.mem_nhds hx).mono (fun y hy => he hy)
    have hdf := ((hf n (by omega)) x hx).differentiableAt (hs.mem_nhds hx)
    have hdg := ((hg n (by omega)) x hx).differentiableAt (hs.mem_nhds hx)
    simp only [Function.iterate_succ_apply']
    change deriv ((deriv^[n]) (fun x => f x-g x)) x =
      deriv ((deriv^[n]) f) x - deriv ((deriv^[n]) g) x
    rw [hh.deriv_eq]
    exact (hdf.hasDerivAt.sub hdg.hasDerivAt).deriv

end Response.SATSign
