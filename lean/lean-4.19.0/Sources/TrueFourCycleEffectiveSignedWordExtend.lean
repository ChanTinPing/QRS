module

public import TrueFourCycleEffectiveSignedOccupiedPerturb
public import TrueFourCycleEffectivePhysicalAnchorPackage
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix Finset
open scoped Classical BigOperators
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem effective_flat_word_extend_one (W : ℝ→Matrix I I ℝ) (k : ℕ)
    {d P : ℝ} (hd : 0≤d)
    (hF : ∀ ts : List ℝ,ts.length=k→∀ i j,|(ts.map W).prod i j|≤d)
    (hW : ∀ t j,columnAbs (W t) j≤P) :
    ∀ ts : List ℝ,ts.length=k+1→∀ i j,|(ts.map W).prod i j|≤d*P := by
  intro ts hlen i j
  let A := ts.take k
  let B := ts.drop k
  have hA : A.length=k := by simp [A,List.length_take,hlen,min_eq_left (Nat.le_succ _)]
  have hB : B.length=1 := by simp [B,List.length_drop,hlen]
  have hEq : A++B=ts := List.take_append_drop _ _
  obtain ⟨t,ht⟩ := List.length_eq_one_iff.mp hB
  rw [←hEq,List.map_append,List.prod_append,ht,List.map_singleton,List.prod_singleton]
  exact effective_product_flat_entry_col (List.map W A).prod (W t) hd (hF _ hA) (hW t) i j

theorem effective_weighted_link_entry_relative {A x y ε : ℝ}
    (hA : 0≤A) (hε : 0≤ε) (hε₁ : ε≤1) (hx : |x-1|≤ε) (hy : |y-1|≤ε) :
    |A*x*y-A|≤(3*ε)*A := by
  rw [show A*x*y-A=A*((x-1)+(y-1)+(x-1)*(y-1)) by ring,abs_mul,abs_of_nonneg hA,mul_comm (3*ε)]
  apply mul_le_mul_of_nonneg_left _ hA
  have H : |(x-1)*(y-1)|≤ε := by
    rw [abs_mul]
    exact (mul_le_mul hx hy (abs_nonneg _) hε).trans
      ((mul_le_mul_of_nonneg_left hε₁ hε).trans_eq (mul_one _))
  exact (abs_add_le _ _).trans
    (((add_le_add (abs_add_le _ _) le_rfl).trans (add_le_add (add_le_add hx hy) H)).trans_eq (by ring))

#print axioms effective_flat_word_extend_one
#print axioms effective_weighted_link_entry_relative
end
end JSP960.TrueFourCycle
