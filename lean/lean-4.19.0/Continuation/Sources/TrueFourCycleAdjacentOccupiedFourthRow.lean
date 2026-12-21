module

-- Source-only: occupied fourth-label cost using actual triple, pair and degree rows.
public import TrueFourCycleAdjacentTripleGuardGeometry
public import Mathlib.Tactic
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw JSP960.BookJointSurvival
open Finset
open scoped BigOperators Classical
noncomputable section

/-- Three incidence constraints pay triple codegree only in the main term.
The mixed and centered terms use, respectively, the pair and degree rows. -/
theorem adjacent_restricted_positive_fourth_row {V : Type*} [Fintype V]
    (A B : V→V→ℝ) (v a c : V) (p C J D E : ℝ)
    (hp : 0≤p) (hC : 0≤C) (hA : ∀ i j,0≤A i j)
    (hB : ∀ i j,|B i j|≤C*(A i j+p))
    (hTriple : (∑ d,A v d*A c d*A d a)≤J)
    (hPair : (∑ d,A v d*A c d)+(∑ d,A v d*A d a)≤D)
    (hDegree : (∑ d,A v d)≤E) :
    (∑ d,A v d*|B c d*B d a|)≤C^2*(J+p*D+p^2*E) := by
  have hLocal (d : V) : A v d*|B c d*B d a|≤
      C^2*(A v d*A c d*A d a+p*(A v d*A c d+A v d*A d a)+p^2*A v d) := by
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul (hB c d) (hB d a) (abs_nonneg _) (mul_nonneg hC (add_nonneg (hA _ _) hp)))
      (hA _ _)).trans_eq ?_
    ring
  calc
    _ ≤ ∑ d,C^2*(A v d*A c d*A d a+p*(A v d*A c d+A v d*A d a)+p^2*A v d) :=
      Finset.sum_le_sum (fun d _=>hLocal d)
    _ = C^2*((∑ d,A v d*A c d*A d a)+
      p*((∑ d,A v d*A c d)+(∑ d,A v d*A d a))+p^2*(∑ d,A v d)) := by
      simp only [←Finset.mul_sum,Finset.sum_add_distrib]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add hTriple (mul_le_mul_of_nonneg_left hPair hp))
        (mul_le_mul_of_nonneg_left hDegree (sq_nonneg p))) (sq_nonneg C)

/-- A genuine occupied fourth is not an artificial closure. It can be removed
from the signed Gram after grouping in (v,a,c), with loss O(1/D+p). -/
theorem native_adjacent_occupied_fourth_row {n : ℕ}
    (G : Graph) (hG : Canonical G) (r : Fin 3↪Fin n) (B : Fin n→Fin n→ℝ)
    {p C D : ℝ} (hp : 0≤p) (hC : 0≤C) (hDef : D=(n:ℝ)*p^2)
    (hB : ∀ i j,|B i j|≤C*(prefixAdjacency G i j+p))
    (hTriple : (tripleNeighbourFinset G r).card≤20)
    (hRows : ∀ i : Fin n,(∑ d,prefixAdjacency G i d)≤2*(n:ℝ)*p)
    (hPair : ∀ i j : Fin n,i≠j → (∑ d,prefixAdjacency G i d*prefixAdjacency G j d)≤2*D) :
    (∑ d : Fin n,if edge (r 0).val d.val∈G then |B (r 2) d*B d (r 1)| else 0)≤
      C^2*(20+6*p*D) := by
  let A := prefixAdjacency (N:=n) G
  have hBit (i d : Fin n) : A i d=(if edge i.val d.val∈G then 1 else 0) :=
    prefix_adjacent_host_edge_indicator G hG i d
  have h0 (i d : Fin n) : 0≤A i d := by rw [hBit]; split <;> norm_num
  have hNe₁ : r 0≠r 1 := fun h=>by have hh := r.injective h; exact (show (0:Fin 3)≠1 by decide) hh
  have hNe₂ : r 0≠r 2 := fun h=>by have hh := r.injective h; exact (show (0:Fin 3)≠2 by decide) hh
  have hTri : (∑ d,A (r 0) d*A (r 2) d*A d (r 1))≤(20:ℝ) := by
    have he (d : Fin n) : A (r 0) d*A (r 2) d*A d (r 1)=A (r 0) d*A (r 1) d*A (r 2) d := by
      rw [show A d (r 1)=A (r 1) d from prefixAdjacency_symm G d (r 1)]
      ring
    simp_rw [he]
    rw [show (∑ d,A (r 0) d*A (r 1) d*A (r 2) d)=_ from triple_common_product_eq_card G hG r]
    exact_mod_cast hTriple
  have hP₂ : (∑ d,A (r 0) d*A d (r 1))≤2*D := by
    simpa only [A,prefixAdjacency_symm G (r 1) _] using hPair (r 0) (r 1) hNe₁
  have hP : (∑ d,A (r 0) d*A (r 2) d)+(∑ d,A (r 0) d*A d (r 1))≤4*D := by
    have h := add_le_add (hPair (r 0) (r 2) hNe₂) hP₂
    exact h.trans_eq (by ring)
  have hU := adjacent_restricted_positive_fourth_row A B (r 0) (r 1) (r 2) p C
    20 (4*D) (2*(n:ℝ)*p) hp hC h0 hB hTri hP (hRows (r 0))
  calc
    _ = ∑ d,A (r 0) d*|B (r 2) d*B d (r 1)| := by
      apply Finset.sum_congr rfl
      intro d _
      rw [hBit]
      split <;> simp_all
    _ ≤ _ := hU.trans_eq (by rw [hDef]; ring)

#print axioms native_adjacent_occupied_fourth_row
end
end JSP960.TrueFourCycle
