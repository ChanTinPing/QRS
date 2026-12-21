module

public import TrueFourCycleActualMixedCappedGeometry
@[expose] public section

/-! A fixed cap above the initial label square cannot be reached
before the first actual invocation. This applies whether or not the
initial host has extra adjacencies among its selected vertices. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookJointSurvival
open JSP960.BookJointSurvival.Timeline PhysicalInvocation
noncomputable section

theorem extraSnapshot_nil_card_le_label_square
    {O C : Type*} {g : Graph} {os : List Offer}
    (P : Presentation O C g os) (seen : Finset ℕ) (seed : Finset Edge) :
    (extraSnapshot P seed seen []).card ≤ seen.card^2 := by
  have h : extraSnapshot P seed seen [] ⊆ seen ×ˢ seen := by
    intro e he
    have hh := (Finset.mem_sdiff.mp he).1
    obtain ⟨_,h₁,h₂⟩ := Finset.mem_filter.mp hh
    exact Finset.mem_product.mpr ⟨h₁,h₂⟩
  exact (Finset.card_le_card h).trans_eq (by rw [Finset.card_product,pow_two])

theorem true_three_seed_initial_below_forty
    {O C : Type*} {g : Graph} {os : List Offer}
    (P : Presentation O C g os) (seen : Finset ℕ) (seed : Finset Edge)
    (hs : seed.card = 3) (hSeen : seen.card ≤ 2*seed.card) :
    (extraSnapshot P seed seen []).card < 40 := by
  have h := extraSnapshot_nil_card_le_label_square P seen seed
  rw [hs] at hSeen
  exact h.trans_lt ((Nat.pow_le_pow_left hSeen 2).trans_lt (by decide))

end
end JSP960.TrueFourCycle
