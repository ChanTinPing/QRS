module

public import TrueFourCycleIndependentOffShortSoleAliasStoppedWheelBank
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset
open scoped Classical
noncomputable section

/-- Formal support side of the actual birth chain. Each succeeding
resource obtains endpoints only from the old resource and its one
new formal vertex; physical label injectivity is not required. -/
def OffShortAliasFreshResourceTrace :
    Finset ℕ→Finset ℕ→List (ℕ×Finset ℕ)→Prop
  | _,_,[] => True
  | U,e,(z,f)::w => z∉U ∧ f⊆insert z e ∧
      OffShortAliasFreshResourceTrace (insert z U) f w

def offShortAliasLastResource (e : Finset ℕ) : List (ℕ×Finset ℕ)→Finset ℕ
  | [] => e
  | (_,f)::w => offShortAliasLastResource f w

/-- A previously enrolled common formal anchor that survives to the
final exposed face was never lost on this arm. A relabel to the same
physical vertex cannot be used to substitute a different formal
anchor. -/
theorem off_short_alias_formal_anchor_persists
    (x : ℕ) (U e : Finset ℕ) (w : List (ℕ×Finset ℕ))
    (hX : x∈U) (hTrace : OffShortAliasFreshResourceTrace U e w)
    (hEnd : x∈offShortAliasLastResource e w) :
    x∈e ∧ ∀ z∈w,x∈z.2 := by
  induction w generalizing U e with
  | nil => exact ⟨hEnd,by simp⟩
  | cons a w ih =>
    rcases a with ⟨z,f⟩
    have ht : z∉U ∧ f⊆insert z e ∧
        OffShortAliasFreshResourceTrace (insert z U) f w := hTrace
    obtain ⟨hf,hAll⟩ := ih (insert z U) f (Finset.mem_insert_of_mem hX) ht.2.2 hEnd
    have he : x∈e := by
      rcases Finset.mem_insert.mp (ht.2.1 hf) with h|h
      · exact (ht.1 (h ▸ hX)).elim
      · exact h
    refine ⟨he,?_⟩
    intro a ha
    rcases List.mem_cons.mp ha with h|h
    · subst a
      exact hf
    · exact hAll a h

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
