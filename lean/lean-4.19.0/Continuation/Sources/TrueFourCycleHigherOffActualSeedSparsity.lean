module

public import TrueFourCycleHigherOffSelectedSignedProduct
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookJointSurvival Finset
open scoped Classical
noncomputable section

theorem higher_off_induced_seed_sparsity_four (host : Finset Edge) (seen U : Finset ℕ)
    (hSeen : seen.card≤4) :
    (within U (within seen host)).card≤4*U.card := by
  have hSub : within U (within seen host)⊆U ×ˢ seen := by
    intro e he
    obtain ⟨hs,hu,_⟩ := Finset.mem_filter.mp he
    exact Finset.mem_product.mpr ⟨hu,(Finset.mem_filter.mp hs).2.2⟩
  calc
    _ ≤ (U ×ˢ seen).card := Finset.card_le_card hSub
    _ = U.card*seen.card := Finset.card_product _ _
    _ ≤ 4*U.card := by
      rw [Nat.mul_comm 4]
      exact Nat.mul_le_mul_left _ hSeen

/-- Nonzero high/off moments have at least two live active rims.
This pays the decoder's initial-vertices/seed-size relation. -/
theorem higher_off_seed_initial_bound_four (root : Fin 4↪ℕ)
    (seen : Finset ℕ) (seed : Finset Edge) (hSeen : seen.card≤4)
    (i j : Fin 4) (hij : i≠j)
    (hi : higherOffPhysicalRim root i∈seed) (hj : higherOffPhysicalRim root j∈seed) :
    0<seed.card ∧ seen.card≤2*seed.card := by
  have hC := Finset.one_lt_card.mpr ⟨_,hi,_,hj,
    fun h=>hij (higher_off_physical_rim_injective root h)⟩
  exact ⟨by omega,by omega⟩

theorem higher_off_fixed_cell_fits_native_width (n s r : ℕ) (hs : s≤4) (hr : r≤16) :
    r+2+2*(2*((2*4+15)*2)*((s+s)*nativeTerminalDepth n)+1)≤nativeTerminalWidth n := by
  unfold nativeTerminalWidth
  have hJ : s+s≤8 := by omega
  have h := Nat.mul_le_mul_right (nativeTerminalDepth n) hJ
  nlinarith only [h,hr]

#print axioms higher_off_fixed_cell_fits_native_width
#print axioms higher_off_induced_seed_sparsity_four
end
end JSP960.TrueFourCycle
