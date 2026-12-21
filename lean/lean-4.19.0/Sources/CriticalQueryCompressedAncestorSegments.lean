module

public import CriticalQueryReducedSegments
public import CriticalQueryAncestorHull
@[expose] public section

/-! Construct the real compressed ancestry segments (rather than
postulating a disjoint stencil): climb to the first special ancestor,
then read the non-special interior downward toward its unique special
tip. Each connector can be scheduled chronologically without another
one asking for the same non-special reveal. -/
namespace JSP960.CriticalQuery.Predictable
open Finset FixedSample
noncomputable section
variable {I : Type*}

theorem ascending_to_next_special (parent : I→Option I) (special : I→Prop)
    (rnk : I→ℕ) (hR : ∀ x y,parent x=some y→ rnk y<rnk x)
    (hRoot : ∀ x,parent x=none→special x)
    (n : ℕ) (x : I) (hn : rnk x≤n) :
    ∃ t y,UntilSpecial parent special x t y := by
  classical
  induction n generalizing x with
  | zero =>
    cases h : parent x with
    | none => exact ⟨[x],x,UntilSpecial.stop x (hRoot x h)⟩
    | some y =>
      have H := hR x y h
      omega
  | succ n ih =>
    by_cases hx : special x
    · exact ⟨[x],x,UntilSpecial.stop x hx⟩
    · cases h : parent x with
      | none => exact False.elim (hx (hRoot x h))
      | some y =>
        have hy : rnk y≤n := by have HH := hR x y h; omega
        obtain ⟨t,z,hz⟩:=ih y hy
        exact ⟨x::t,z,UntilSpecial.more x y t z hx h hz⟩

theorem special_at_reduced_tip (next : I→Option I) (special : I→Prop) (x y : I) (t : List I)
    (h : UntilSpecial next special x t y) : special y := by induction h <;> assumption

theorem climb_interior_descends_to_special_tip
    (parent child : I→Option I) (special : I→Prop)
    (hCouple : ∀ a b,¬special a→parent b=some a→child a=some b)
    (x y w z incoming : I) (s t : List I)
    (hClimb : UntilSpecial parent special x s y)
    (hIn : parent incoming=some x)
    (hContinue : UntilSpecial child special incoming t z)
    (hw : w∈s) (hW : ¬special w) :
    ∃ t',UntilSpecial child special w t' z := by
  induction hClimb generalizing incoming t with
  | stop x hX =>
    have he := List.mem_singleton.mp hw
    exact False.elim (hW (he.symm ▸ hX))
  | more x xp s y hx hp hTail ih =>
    have hNext : UntilSpecial child special x (x::t) z :=
      UntilSpecial.more x incoming t z hx (hCouple x incoming hx hIn) hContinue
    rcases List.mem_cons.mp hw with h|h
    · exact ⟨x::t,h.symm ▸ hNext⟩
    · exact ih x (x::t) hp hNext h

theorem compressed_interiors_disjoint
    (parent child : I→Option I) (special : I→Prop)
    (hCouple : ∀ a b,¬special a→parent b=some a→child a=some b)
    (a₁ a₂ x₁ x₂ z₁ z₂ : I) (s₁ s₂ : List I)
    (hAncestry₁ : UntilSpecial parent special a₁ s₁ z₁)
    (hAncestry₂ : UntilSpecial parent special a₂ s₂ z₂)
    (hParent₁ : parent x₁=some a₁) (hParent₂ : parent x₂=some a₂)
    (hTip₁ : special x₁) (hTip₂ : special x₂) (hDifferent : x₁≠x₂)
    (w : I) (hw : ¬special w) (h₁ : w∈s₁) (h₂ : w∈s₂) : False := by
  obtain ⟨l₁,h₁⟩:=climb_interior_descends_to_special_tip parent child special hCouple
    a₁ z₁ w x₁ x₁ s₁ [x₁] hAncestry₁ hParent₁ (UntilSpecial.stop x₁ hTip₁) h₁ hw
  obtain ⟨l₂,h₂⟩:=climb_interior_descends_to_special_tip parent child special hCouple
    a₂ z₂ w x₂ x₂ s₂ [x₂] hAncestry₂ hParent₂ (UntilSpecial.stop x₂ hTip₂) h₂ hw
  exact hDifferent (until_special_unique child special w x₁ x₂ l₁ l₂ h₁ h₂).1

#print axioms ascending_to_next_special
#print axioms compressed_interiors_disjoint
end
end JSP960.CriticalQuery.Predictable

