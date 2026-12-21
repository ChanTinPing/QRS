module

public import TrueFourCycleFreshShortPhysicalSymmetric
@[expose] public section

namespace JSP960.TrueFourCycle
open scoped BigOperators
noncomputable section

/-- Fixed edge focus, fixed set of old vertices, actually decoded third
vertex. Each forbidden vertex costs at most its two child orientations. -/
theorem off_fresh_short_backwards_old_width
    {X : Type*} [DecidableEq X] (C : Finset X) (third : X → ℕ)
    (side : X → Fin 2) (F : Finset ℕ)
    (hInj : ∀ x∈C, ∀ y∈C, third x=third y → side x=side y → x=y) :
    (C.filter (fun x => third x∈F)).card ≤ 2*F.card := by
  classical
  have hc : (C.filter (fun x => third x∈F)).card ≤
      (F ×ˢ (Finset.univ : Finset (Fin 2))).card := by
    apply Finset.card_le_card_of_injOn (fun x => (third x,side x))
    · intro x hx
      exact Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hx).2,Finset.mem_univ _⟩
    · intro x hx y hy he
      exact hInj x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1
        (congrArg Prod.fst he) (congrArg Prod.snd he)
  simpa [Finset.card_product, mul_comm] using hc

end
end JSP960.TrueFourCycle
