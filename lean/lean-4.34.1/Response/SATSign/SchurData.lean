module

public import Response.SATSign.ExpFull
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Nat.Choose.Basic
@[expose] public section

/-! Exact arithmetic part of the ten-row Schur certificate. The input
box is conditional, and the analytic identification of these rows with
the response kernel is separate. No floating-point evaluation enters. -/
namespace Response.SATSign

namespace Schur

def witness : List ℤ :=
  [10000,3556,1848,1178,850,664,546,465,406,360]

def qfloor (q : ℚ) : ℤ := q.num / (q.den : ℤ)

def dot (a b : List ℚ) : ℚ := (List.zipWith (· * ·) a b).sum

def zLo : List ℚ := (orbitLimits.take 11).map fun (_,I) =>
  3 * alphaNumerators.lo * (I.lo : ℚ)^2 / (2*alphaScale*(orbitScale : ℚ)^2)

def zHi : List ℚ := (orbitLimits.take 11).map fun (_,I) =>
  3 * alphaNumerators.hi * (I.hi : ℚ)^2 / (2*alphaScale*(orbitScale : ℚ)^2)

def zMid : List ℚ := List.zipWith (fun l u => (l+u)/2) zLo zHi

def zRad : List ℚ := List.zipWith (fun u m => u-m) zHi zMid

def pol (j : ℕ) : List ℚ := (List.range 11).map fun k =>
  (-1)^(k+1) * ((j.choose (k+1) : ℕ) : ℚ)

def exLo (x : ℚ) : ℚ := (expEnclosure (qfloor (x*orbitScale))).lo / (orbitScale : ℚ)

def exHi (x : ℚ) : ℚ := (expEnclosure (qfloor (x*orbitScale)+1)).hi / (orbitScale : ℚ)

def midExp (j : ℕ) : ℚ := dot (pol j) zMid

def radExp (j : ℕ) : ℚ := dot ((pol j).map abs) zRad

def triple (j : ℕ) : ℚ × ℚ × ℚ :=
  let x := midExp j
  let r := radExp j
  let l := exLo x
  (l, (exHi x-l)*(1+r), exHi (x+r)*r^2/2)

def exponentsChecked : Bool := (List.range 12).all fun j =>
  let x := midExp j
  let r := radExp j
  0 ≤ r && -32 ≤ x && x+r ≤ 31

def coeff (a : ℕ) (val : ℕ → ℤ) (shift j : ℕ) : ℚ :=
  if shift ≤ j then
    let i := j-shift
    if i ≤ a then
      ((List.range (i+1)).map fun t =>
        (val t : ℚ) * (a.choose t : ℕ) * ((a-t).choose (i-t) : ℕ) * (-1)^(i-t)).sum
    else 0
  else 0

def bern (a : ℕ) (val : ℕ → ℤ) (shift : ℕ) : ℚ × ℚ :=
  let J := List.range 12
  let c := J.map (coeff a val shift)
  let ts := J.map triple
  let w := List.zipWith (fun b d => b*d.1) c ts
  let col (k : ℕ) := J.map fun j => (pol j).getD k 0
  let uncert₁ := ((List.range 11).map fun k => abs (dot (col k) w) * zRad.getD k 0).sum
  let uncert₂ := (List.zipWith (fun b d => |b| *d.2.1) c ts).sum
  let left := (List.zipWith (fun b d => min b 0*d.2.2) c ts).sum
  let right := (List.zipWith (fun b d => max b 0*d.2.2) c ts).sum
  (w.sum-uncert₁-uncert₂+left,w.sum+uncert₁+uncert₂+right)

def G : List ℚ := (List.range 11).map fun a =>
  (bern a (fun j => witness.getD (min j 9) 0) 1).2

def rowBound (k : ℕ) : ℚ :=
  let z := G.getD 0 0 + ((List.range 10).map fun a =>
    (G.getD (a+1) 0-G.getD a 0) * (bern (a+1) (fun j => if j<k then 1 else 0) 0).1).sum
  let upper := ((orbitLimits.getD (k-1) (0,⟨0,0⟩)).2.hi : ℚ)
  3 * alphaNumerators.hi * upper / (alphaScale * orbitScale * witness.getD (k-1) 1) * z

theorem exponent_range_checked : exponentsChecked = true := by
  decide +kernel

theorem G_decreases :
    G.Pairwise (fun x y => y < x) ∧ G.all (0 < ·) = true := by
  decide +kernel

/-- The arithmetic one-line ceiling verifies the uniform claim at every row. -/
theorem output_bound_checked :
    (List.range 10).all (fun i => rowBound (i+1) ≤ (960524939881:ℚ)/10^12) = true := by
  decide +kernel

end Schur
end Response.SATSign
