module

public import BookPrivateCavityBFLForwardSideBalance
@[expose] public section

namespace JSP960.BookPrivateCavity
open JSP960.RemovalTerminalLaw JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookJointSurvival

theorem regularForwardSide_labels_partition (b ell k : ℕ) (hb : 2≤b) (hℓ : ell<b-1) :
    (Finset.range b ∪ {b+k+1}) ∪ (Finset.univ : Finset (Fin (k+1))).image
        (regularForwardSideFan b ell k hb hℓ).label = Finset.range (b+k+2) := by
  ext x
  simp only [Finset.mem_union,Finset.mem_range,Finset.mem_singleton,Finset.mem_image,Finset.mem_univ,
    true_and]
  constructor
  · rintro ((h | h) | ⟨i,hi⟩)
    · omega
    · omega
    · change b+i.val=x at hi
      have := i.2
      omega
  · intro h
    by_cases h₀ : x<b
    · exact Or.inl (Or.inl h₀)
    · by_cases h₁ : x=b+k+1
      · exact Or.inl (Or.inr h₁)
      · refine Or.inr ⟨⟨x-b,by omega⟩,?_⟩
        change b+(x-b)=x
        omega

theorem exceptionalForwardSide_labels_partition (b k : ℕ) :
    (Finset.range (b+1) ∪ {b+2,b+k+4}) ∪ (Finset.univ : Finset (Fin (k+2))).image
        (exceptionalForwardSideFan b k).label = Finset.range (b+k+5) := by
  ext x
  simp only [Finset.mem_union,Finset.mem_range,Finset.mem_insert,Finset.mem_singleton,Finset.mem_image,
    Finset.mem_univ,true_and]
  constructor
  · rintro ((h | h | h) | ⟨i,hi⟩)
    · omega
    · omega
    · omega
    · change exceptionalSideLabel b k i=x at hi
      have := i.2
      unfold exceptionalSideLabel at hi
      split at hi <;> omega
  · intro h
    by_cases h₀ : x < b+1
    · exact Or.inl (Or.inl h₀)
    · by_cases h₁ : x=b+2
      · exact Or.inl (Or.inr (Or.inl h₁))
      · by_cases h₂ : x=b+k+4
        · exact Or.inl (Or.inr (Or.inr h₂))
        · by_cases h₃ : x=b+1
          · exact Or.inr ⟨0,by
              have hZero : exceptionalSideLabel b k 0 = b+1 := by simp [exceptionalSideLabel]
              exact hZero.trans h₃.symm⟩
          · let i : Fin (k+2) := ⟨x-(b+2),by omega⟩
            have hi : i ≠ 0 := by
              intro he
              have h' := congrArg Fin.val he
              change x-(b+2)=0 at h'
              omega
            refine Or.inr ⟨i,?_⟩
            change exceptionalSideLabel b k i=x
            rw [exceptionalSideLabel,ite_eq_right hi]
            change b+2+(x-(b+2))=x
            omega

end JSP960.BookPrivateCavity

