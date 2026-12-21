module

public import TrueFourCycleEffectiveSignedResourceProxyPathOneClockLengthHead
public import TrueFourCycleEffectiveSignedResourceProxyPathTwoClockLengthHead
public import TrueFourCycleEffectiveSignedResourceProxyPathRectangularHead
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix Finset
open scoped Classical BigOperators
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

def effectiveProxyTotalLengthPairs (K o : ℕ) : Finset (ℕ×ℕ) :=
  ((range (K+1) ×ˢ range (K+1)).filter (fun p=>p.1+p.2+o≤K))

theorem effective_proxy_total_pairs_include_fixed_head (K o d : ℕ)
    (hK : 2*d+o≤K) :
    range d ×ˢ range d⊆effectiveProxyTotalLengthPairs K o := by
  intro z hz
  obtain ⟨h0,h1⟩ := mem_product.mp hz
  have ha := mem_range.mp h0
  have hb := mem_range.mp h1
  exact mem_filter.mpr ⟨mem_product.mpr
    ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩,by omega⟩

omit [DecidableEq I] in
/-- Pass from an infinite signed-minus-rectangular-head bound and
a short total-length cutoff estimate to the actual signed remainder.
Absolute values are outside the sum of retained terms at each
occupied pair, never outside each path word or phase integral. -/
theorem effective_proxy_total_cut_after_rectangular_head
    (M : Matrix I I ℝ) (hM : ∀ i j,0≤M i j)
    (A : (ℕ×ℕ)→Matrix I I ℝ) (full : Matrix I I ℝ)
    (K o d : ℕ) (hK : 2*d+o≤K) :
    let S := effectiveProxyTotalLengthPairs K o
    let Q := range d ×ˢ range d
    effectiveOccupiedAbs M (∑ p∈S\Q,A p) ≤
      effectiveOccupiedAbs M (full-(∑ p∈Q,A p))+
        effectiveOccupiedAbs M (full-(∑ p∈S,A p)) := by
  intro S Q
  have hQ : Q⊆S := effective_proxy_total_pairs_include_fixed_head K o d hK
  have hE : (∑ p∈S\Q,A p)+(∑ p∈Q,A p)=∑ p∈S,A p :=
    sum_sdiff hQ
  have hEq : (∑ p∈S\Q,A p)=(full-(∑ p∈Q,A p))-(full-(∑ p∈S,A p)) := by
    ext x y
    have HH := congrArg (fun (B : Matrix I I ℝ)=>B x y) hE
    simp only [Matrix.add_apply] at HH
    simp only [Matrix.sub_apply]
    linarith only [HH]
  rw [hEq]
  unfold effectiveOccupiedAbs
  simp_rw [←sum_add_distrib]
  apply sum_le_sum
  intro x _
  apply sum_le_sum
  intro y _
  rw [←mul_add,Matrix.sub_apply]
  exact mul_le_mul_of_nonneg_left (abs_sub _ _) (hM x y)

#print axioms effective_proxy_total_cut_after_rectangular_head
end
end JSP960.TrueFourCycle
