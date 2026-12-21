module

public import Response.Regular.ShortRules
@[expose] public section

noncomputable section
namespace Response.Regular
variable {C : Type*} [Fintype C] [DecidableEq C] {y : ℝ}

def lineMomentBound (q : ℕ) (y : ℝ) (v : Labels C → ℝ) :=
  q * (subMass (hardSet C) (hardSet C) y * (y * ∑ i ∈ hardSet C, (∑ j, v (i,j))^2))

def colMomentBound (q : ℕ) (y : ℝ) (v : Labels C → ℝ) :=
  q * (subMass (hardSet C) (hardSet C) y * (y * ∑ j ∈ hardSet C, (∑ i, v (i,j))^2))

def cellMomentBound (q : ℕ) (y : ℝ) (v : Labels C → ℝ) :=
  (q:ℝ)^2 * (subMass (hardSet C) (hardSet C) y *
    (y^2 * ∑ i ∈ hardSet C, ∑ j ∈ hardSet C, (v (i,j))^2))

def baseMomentBound (q : ℕ) (y : ℝ) (v : Labels C → ℝ) :=
  2*(2*(lineMomentBound q y v + colMomentBound q y v) + cellMomentBound q y v)

def mixedMomentBound (q : ℕ) (y : ℝ) (v : Labels C → Labels C → ℝ) (a : Labels C) :=
  2*(2*(2^2*lineMomentBound q y (v (none,a.2)) + 2^2*colMomentBound q y (v (a.1,none))) +
    3^2*(4^2*(4*∑ k : Bool × Bool, cellMomentBound q y (v (mask a k)))))

theorem short_direct (hy : 0 ≤ y) (q : ℕ) (v : Labels C → ℝ) :
    subMean (hardSet C) (hardSet C) y (shortSq q (directPrice v)) ≤ baseMomentBound q y v :=
  short_add hy (short_add hy (mean_line_sq _ _ hy v q) (mean_col_sq _ _ hy v q))
    (mean_cells_sq _ _ hy v q)

theorem short_changed (hy : 0 ≤ y) (q : ℕ) (p : ℝ)
    (T : Labels C → Labels C → ℝ) (a : Labels C) :
    subMean (hardSet C) (hardSet C) y (shortSq q (changedPrice p T a)) ≤
      mixedMomentBound q y (rowShift p T) a := by
  let v := rowShift p T
  have e := short_all hy
    (fun k : Bool × Bool => fun I J => selectedCells I J (v (mask a k)))
    (fun k => cellMomentBound q y (v (mask a k)))
    (fun k => mean_cells_sq (hardSet C) (hardSet C) hy (v (mask a k)) q)
  norm_num [Fintype.card_prod] at e
  exact short_add hy (short_add hy (short_mul hy 2 (mean_line_sq _ _ hy (v (none,a.2)) q))
    (short_mul hy 2 (mean_col_sq _ _ hy (v (a.1,none)) q)))
      (short_mul hy 3 (short_mul hy 4 e))

end Response.Regular
