module

-- Source-only: fixed passive edge weighted incidence pays only real anchors
-- and the actual restricted row, for either endpoint orientation.
public import TrueFourCycleAdjacentOpenEndpointFold
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset
open scoped Classical BigOperators
noncomputable section
local instance (n : ℕ) : Fintype (AdjacentWedgeKey n) := by
  unfold AdjacentWedgeKey
  exact Fintype.ofFinite _

def adjacentOpenSwap (n : ℕ) : AdjacentWedgeKey n≃AdjacentWedgeKey n where
  toFun w := ⟨(w.v,w.c,w.a),w.property.2.1,w.property.1,w.property.2.2.symm⟩
  invFun w := ⟨(w.v,w.c,w.a),w.property.2.1,w.property.1,w.property.2.2.symm⟩
  left_inv w := by cases w; rfl
  right_inv w := by cases w; rfl

theorem adjacent_open_endpoint_right_weighted_charge {n : ℕ}
    (K : AdjacentWedgeKey n→ℝ) (keep : AdjacentWedgeKey n→Prop)
    (H : Fin n→Finset (Fin n)) (hSym : ∀ v c,c∈H v ↔ v∈H c)
    (c : Fin n) (E : Fin n→ℝ) (T : Fin n→Prop) (D R S ξ : ℝ)
    (hD : ((H c).card:ℝ)≤D) (hR : 0≤R) (hS : 0≤S) (hξ : 0≤ξ)
    (hE : ∀ a,E a ≤ ξ+(if T a then 1 else 0))
    (hZero : ∀ w,w.c∉H w.v→K w=0)
    (hAll : ∀ v,c∈H v→
      (∑ a : Fin n,adjacentOpenDenseWedge (fun w=>if keep w then |K w| else 0) v a c)≤R)
    (hTarget : ∀ v,c∈H v→
      (∑ a : Fin n,adjacentOpenDenseWedge (fun w=>if keep w ∧ T w.a then |K w| else 0) v a c)≤S) :
    (∑ w : AdjacentWedgeKey n,if w.c=c ∧ keep w then |K w| * E w.a else 0)≤D*(ξ*R+S) := by
  let F (w : AdjacentWedgeKey n) := if keep w then |K w| * E w.a else 0
  let A (w : AdjacentWedgeKey n) := if keep w then |K w| else 0
  let B (w : AdjacentWedgeKey n) := if keep w ∧ T w.a then |K w| else 0
  have hP (w : AdjacentWedgeKey n) : F w≤ξ*A w+B w := by
    by_cases hk : keep w
    · have h := mul_le_mul_of_nonneg_left (hE w.a) (abs_nonneg (K w))
      by_cases ht : T w.a <;> simp only [F,A,B,hk,ht,true_and,ite_true,ite_false] at h ⊢ <;>
        nlinarith only [h]
    · simp [F,A,B,hk]
  have hZero' (w : AdjacentWedgeKey n) (hw : w.c∉H w.v) : F w=0 := by
    simp [F,hZero w hw]
  have hRow (v : Fin n) (hv : c∈H v) :
      (∑ a : Fin n,adjacentOpenDenseWedge F v a c)≤ξ*R+S := by
    calc
      _≤∑ a : Fin n,(ξ*adjacentOpenDenseWedge A v a c+adjacentOpenDenseWedge B v a c) := by
        apply sum_le_sum
        intro a _
        by_cases h : v≠a ∧ v≠c ∧ a≠c
        · simpa only [adjacentOpenDenseWedge,dite_eq_left h] using hP (⟨(v,a,c),h⟩ : AdjacentWedgeKey n)
        · simp [adjacentOpenDenseWedge,h]
      _≤_ := by
        rw [sum_add_distrib,←mul_sum]
        exact add_le_add (mul_le_mul_of_nonneg_left (hAll v hv) hξ) (hTarget v hv)
  have h := adjacent_open_fixed_right_anchors F H hSym c D (ξ*R+S) hD
    (add_nonneg (mul_nonneg hξ hR) hS) hZero' hRow
  refine le_trans (le_of_eq ?_) h
  apply sum_congr rfl
  intro w _
  by_cases hw : w.c=c <;> simp [F,hw]

/-- Reverse only the carriers and retain the original integrand. This
is not a symmetry assertion for K or its heterogeneous clock laws. -/
theorem adjacent_open_endpoint_charge_reverse {n : ℕ}
    (F : AdjacentWedgeKey n→ℝ) (a : Fin n) :
    (∑ w : AdjacentWedgeKey n,if w.a=a then F w else 0) =
      ∑ w : AdjacentWedgeKey n,if w.c=a then F (adjacentOpenSwap n w) else 0 := by
  symm
  exact Equiv.sum_comp (adjacentOpenSwap n) (fun w=>if w.a=a then F w else 0)

#print axioms adjacent_open_endpoint_right_weighted_charge
#print axioms adjacent_open_endpoint_charge_reverse
end
end JSP960.TrueFourCycle
