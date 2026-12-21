module

public import Mathlib.Analysis.Calculus.LocalExtr.Rolle
public import Mathlib.Data.Fin.SuccPred
@[expose] public section

namespace Response.SATSign
open Set

/-- Repeated Rolle for the interpolation stage. Each derivative root is
taken in a distinct adjacent gap; knowing that the values agree but not
where the gaps are would not suffice for iteration. -/
theorem repeated_rolle {a b : ℝ} (n : ℕ) (f : ℝ → ℝ)
    (x : Fin (n+1) → ℝ) (hx : StrictMono x) (hmem : ∀ i, x i ∈ Icc a b)
    (hC : ∀ k ≤ n, ContinuousOn ((deriv^[k]) f) (Icc a b))
    (hz : ∀ i, f (x i) = 0) :
    ∃ y ∈ Icc a b, ((deriv^[n]) f) y = 0 := by
  induction n generalizing f with
  | zero =>
    refine ⟨x 0,hmem 0,?_⟩
    simpa using hz 0
  | succ n ih =>
    have hh (i : Fin (n+1)) :
        ∃ y ∈ Ioo (x i.castSucc) (x i.succ), deriv f y = 0 := by
      apply exists_deriv_eq_zero (hx i.castSucc_lt_succ) ?_ ((hz _).trans (hz _).symm)
      have h0 : ContinuousOn f (Icc a b) := by simpa using hC 0 (by omega)
      exact h0.mono (Icc_subset_Icc_left (hmem _).1 |>.trans (Icc_subset_Icc_right (hmem _).2))
    choose y hy hzy using hh
    have hmy : StrictMono y := by
      intro i j hij
      have hc := hx.monotone (Fin.succ_le_castSucc_iff.2 hij)
      exact (hy i).2.trans_le (hc.trans (hy j).1.le)
    have hmem' (i : Fin (n+1)) : y i ∈ Icc a b :=
      ⟨(hmem i.castSucc).1.trans (hy i).1.le, (hy i).2.le.trans (hmem i.succ).2⟩
    have hc' (k : ℕ) (hk : k ≤ n) :
        ContinuousOn ((deriv^[k]) (deriv f)) (Icc a b) := by
      simpa only [Function.iterate_succ_apply] using hC (k+1) (by omega)
    simpa only [Function.iterate_succ_apply] using ih (deriv f) y hmy hmem' hc' hzy

end Response.SATSign
