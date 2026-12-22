module

public import CriticalQueryCodegreeCentering
public import CriticalQueryTripleGenealogy
@[expose] public section

/-!
# Real-host payoff at a mixed private terminal leg
There is only one mixed endpoint average. The earlier pair need not have
independent labels; the bound is pointwise for that pair and for the long
leg's last branching/marked ancestor. Repeated physical labels are zero.
-/
namespace JSP960.CriticalQuery.FixedSample
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]
noncomputable section

def thirdCodegree (G : SimpleGraph V) [DecidableRel G.Adj] (x y z : V) : ℝ :=
  if x ≠ y ∧ x ≠ z ∧ y ≠ z then
    (hostHits G z (neighbors G x ∩ neighbors G y)).card else 0

theorem thirdCodegree_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] (x y z : V) :
    0 ≤ thirdCodegree G x y z := by
  unfold thirdCodegree
  split <;> positivity

theorem intersection_is_codegree (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) (hxy : x ≠ y) :
    ((neighbors G x ∩ neighbors G y).card : ℝ) = codegreeOff G x y := by
  rw [codegreeOff,ite_eq_right hxy]
  congr 2
  ext z
  simp [neighbors,hostHits,and_comm]

theorem sum_thirdCodegree_le (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V)
    (hxy : x ≠ y) (Δ : ℝ) (hd : ∀ z, degreeReal G z ≤ Δ) :
    (∑ z, thirdCodegree G x y z) ≤ Δ*codegreeOff G x y := by
  classical
  let C := neighbors G x ∩ neighbors G y
  have hc : (C.card : ℝ) = codegreeOff G x y := intersection_is_codegree G x y hxy
  have h0 (z : V) : thirdCodegree G x y z ≤ (hostHits G z C).card := by
    unfold thirdCodegree
    split <;> simp [C]
  have h1 : (∑ z : V, ((hostHits G z C).card : ℝ)) = ∑ w ∈ C, degreeReal G w := by
    simp only [← Nat.cast_sum,degreeReal,neighbors]
    exact_mod_cast (twoStep_incidence G (univ : Finset V) C)
  calc
    _ ≤ ∑ z, ((hostHits G z C).card : ℝ) := sum_le_sum (fun z _ => h0 z)
    _ = ∑ w ∈ C, degreeReal G w := h1
    _ ≤ ∑ _w ∈ C, Δ := sum_le_sum (fun w _ => hd w)
    _ = _ := by rw [sum_const,nsmul_eq_mul,hc,mul_comm]

/-- The uniform row cap u usually equals C ν^s/n.  For a pair in the same
queue or for a third mark in a separate root family, the same pointwise
positive bound pays the long private terminal leg / mixed root law. -/
theorem mixed_third_endpoint_bound (G : SimpleGraph V) [DecidableRel G.Adj]
    (x y a : V) (hxy : x ≠ y) (K : V → V → ℝ)
    (u Δ B : ℝ) (hu : 0 ≤ u) (hΔ : 0 ≤ Δ) (hK : ∀ z, K a z ≤ u)
    (hdeg : ∀ z, degreeReal G z ≤ Δ) (hcode : codegreeOff G x y ≤ B) :
    (∑ z, K a z*thirdCodegree G x y z) ≤ u*Δ*B := by
  have hh := sum_le_sum (s := (univ : Finset V)) (fun z _ =>
    mul_le_mul_of_nonneg_right (hK z) (thirdCodegree_nonneg G x y z))
  rw [← mul_sum] at hh
  apply hh.trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hu
  exact (sum_thirdCodegree_le G x y hxy Δ hdeg).trans (mul_le_mul_of_nonneg_left hcode hΔ)

#print axioms sum_thirdCodegree_le
#print axioms mixed_third_endpoint_bound
end
end JSP960.CriticalQuery.FixedSample

