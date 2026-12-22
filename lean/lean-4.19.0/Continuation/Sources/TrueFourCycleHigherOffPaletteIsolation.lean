module

public import TrueFourCycleHigherOffExceptionalHome
public import TrueFourCycleHigherOffFourCornerBlocks
public import TrueFourCycleHigherOffFiniteCells
@[expose] public section

namespace JSP960.TrueFourCycle
open scoped Classical
noncomputable section

def higherPaletteStep {A : Type*} (B : Set A) (a b : A) : Prop :=
  a=b ∨ a∈B ∧ b∈B

theorem higher_palette_step_trans {A : Type*} (B : Set A) :
    ∀ ⦃a b c⦄, higherPaletteStep B a b → higherPaletteStep B b c → higherPaletteStep B a c := by
  intro a b c ha hb
  rcases ha with rfl|⟨ha,hb₁⟩
  · exact hb
  rcases hb with rfl|⟨hb₂,hc⟩
  · exact Or.inr ⟨ha,hb₁⟩
  · exact Or.inr ⟨ha,hc⟩

theorem higher_palette_path_from_root {A : Type*} (B : Set A) {a b : A}
    (h : Relation.ReflTransGen (higherPaletteStep B) a b) :
    higherPaletteStep B a b := by
  induction h with
  | refl => exact Or.inl rfl
  | tail _ hStep ih => exact higher_palette_step_trans B ih hStep

/-- For a shared key, its two traces can either use the same focus color
or distinct colors within the exceptional block. Transport to the
several literal initial roots (one for each color across both replicas)
is exact even if the key was not followed by an invocation. -/
theorem higher_palette_shared_key_stays_in_block {A : Type*} (B : Set A)
    {a b u v : A}
    (ha : Relation.ReflTransGen (higherPaletteStep B) a u)
    (hb : Relation.ReflTransGen (higherPaletteStep B) b v)
    (huv : higherPaletteStep B u v) :
    a=b ∨ a∈B ∧ b∈B := by
  have h₁ := higher_palette_path_from_root B ha
  have h₂ : higherPaletteStep B v b := by
    rcases higher_palette_path_from_root B hb with h|⟨h₁,h₂⟩
    · exact Or.inl h.symm
    · exact Or.inr ⟨h₂,h₁⟩
  exact higher_palette_step_trans B (higher_palette_step_trans B h₁ huv) h₂

#print axioms higher_palette_shared_key_stays_in_block
end
end JSP960.TrueFourCycle
