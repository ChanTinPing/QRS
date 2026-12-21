module

public import Response.ER.Circuit
public import Mathlib.Data.Fintype.BigOperators
@[expose] public section
open Finset
noncomputable section
namespace Response.ER.Circuit
variable {E : Type} [Fintype E] [DecidableEq E] (R : E → E → Prop)

/-- Delete the exceptional bits from the search for a short supported
set. The cost is one bit per exception and one per g remaining coordinates. -/
theorem encode (bad : Finset E) {g : ℕ} (hg : 0 < g)
    (h : ∀ t : Finset E, Minimal R t → Disjoint t bad → g ≤ t.card) :
    ∃ u : Finset E, u.card ≤ bad.card + Fintype.card E / g ∧
      ∀ b c, Fixed R b → Fixed R c → (∀ x ∈ u, b x = c x) → b = c := by
  obtain ⟨u,hu,hc⟩ := determine R (univ \ bad) g (fun t ht hm => h t hm
    (disjoint_of_subset_left ht disjoint_sdiff_self_left))
  refine ⟨bad ∪ u,(card_union_le _ _).trans (Nat.add_le_add_left ?_ _),?_⟩
  · exact (Nat.le_div_iff_mul_le hg).mpr ((mul_comm _ _).le.trans (hu.trans (card_le_univ _)))
  intro b c hb hc' he
  apply hc b c hb hc' _ (fun x hx => he x (mem_union_right _ hx))
  intro x hx
  simp only [mem_sdiff,mem_univ,true_and,not_not] at hx
  exact he x (mem_union_left _ hx)

theorem count (bad : Finset E) {g : ℕ} (hg : 0 < g)
    (h : ∀ t : Finset E, Minimal R t → Disjoint t bad → g ≤ t.card)
    (S : Finset (E → Bool)) (hs : ∀ b ∈ S, Fixed R b) :
    S.card ≤ 2^(bad.card + Fintype.card E / g) := by
  obtain ⟨u,hu,hc⟩ := encode R bad hg h
  let f : S → (u → Bool) := fun b x => b.val x.val
  have hi : Function.Injective f := by
    intro a b hab
    exact Subtype.ext (hc a b (hs _ a.property) (hs _ b.property)
      (fun x hx => congrFun hab ⟨x,hx⟩))
  have hx := Fintype.card_le_of_injective f hi
  simp only [Fintype.card_fun,Fintype.card_coe,Fintype.card_bool] at hx
  exact hx.trans (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hu)
end Response.ER.Circuit
