module

public import BookPrivateCavitySameMStaticChordPins
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open Reservoir
variable {V : Type*} [DecidableEq V]

theorem numbered_pins_subset_iff {k : ℕ} (P : NumberedTipPath V k) (c : Fin (k+1) → Bool)
    (X : RowState V) :
    ((numberedPathPins P c).1⊆X.1 ∧ (numberedPathPins P c).2⊆X.2) ↔
      ∀ i,P.tip i∈(if c i then X.1 else X.2) := by
  unfold numberedPathPins
  constructor
  · intro h i
    cases hi : c i
    · simpa only [hi, Bool.false_eq_true, ite_false] using
        h.2 (Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩,rfl⟩)
    · simpa only [hi, ite_true] using
        h.1 (Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩,rfl⟩)
  · intro h
    constructor <;> intro x hx <;> obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx <;>
      simpa only [(Finset.mem_filter.mp hi).2,Bool.false_eq_true,ite_false,ite_true] using h i

variable [Fintype V]

theorem physical_colored_support_subset_pins {k : ℕ}
    (F : Finset (Sym2 V)) (uv : Bool) (d parity : ℕ) (P : NumberedTipPath V k)
    (c : Fin (k+1)→Bool) (X : RowState V)
    (hX : X∈cappedRowStates F uv d parity)
    (hrow : ∀ i, (P.tip i∈X.1 ∧ P.tip i∉X.2 ∧ c i=true) ∨
        (P.tip i∈X.2 ∧ P.tip i∉X.1 ∧ c i=false)) :
    X∈cappedPinnedRows F uv d parity (numberedPathPins P c) := by
  apply Finset.mem_filter.mpr
  refine ⟨hX,(numbered_pins_subset_iff P c X).2 ?_⟩
  intro i
  rcases hrow i with ⟨hi,_,hc⟩|⟨hi,_,hc⟩ <;> simpa [hc] using hi

/-- Along a simple frozen path through the XOR row support the true colours alternate.
This uses the exact triangle test of the row kernel, not an independent colour model. -/
theorem capped_frozen_XOR_path_colours {k : ℕ}
    (F : Finset (Sym2 V)) (uv : Bool) (d parity : ℕ) (P : NumberedTipPath V k)
    (X : RowState V) (hX : X∈cappedRowStates F uv d parity)
    (hSteps : ∀ i,numberedStep P i∈F)
    (hXor : ∀ i,(P.tip i∈X.1 ∧ P.tip i∉X.2) ∨ (P.tip i∈X.2 ∧ P.tip i∉X.1)) :
    ∃ c : Fin (k+1)→Bool,
      X∈cappedPinnedRows F uv d parity (numberedPathPins P c) ∧
      ∀ i : Fin k, c i.castSucc≠c i.succ := by
  let c : Fin (k+1)→Bool := fun i=>decide (P.tip i∈X.1)
  refine ⟨c,physical_colored_support_subset_pins F uv d parity P c X hX ?_,?_⟩
  · intro i
    rcases hXor i with ⟨ha,hb⟩|⟨ha,hb⟩
    · exact Or.inl ⟨ha,hb,by simp [c,ha]⟩
    · exact Or.inr ⟨ha,hb,by simp [c,hb]⟩
  · intro i h
    classical
    have hXok : twoRowsOkay F X.1 X.2 uv := by
      unfold cappedRowStates at hX
      exact (Finset.mem_filter.mp hX).2.1
    have hDis := hXok.1
    have hNe : P.tip i.castSucc≠P.tip i.succ := by
      intro hh
      have hFin := congrArg Fin.val (P.tip.injective hh)
      change i.val=i.val+1 at hFin
      omega
    rcases hXor i.castSucc with ⟨ha,hb⟩|⟨ha,hb⟩ <;>
      rcases hXor i.succ with ⟨haa,hbb⟩|⟨haa,hbb⟩
    · exact Finset.disjoint_left.mp hDis (hSteps i) (Finset.mem_union_left _
        ((rowForbidden_mk X.1 _ _).mpr ⟨ha,haa,hNe⟩))
    · simp [c,ha,hbb] at h
    · simp [c,hb,haa] at h
    · exact Finset.disjoint_left.mp hDis (hSteps i) (Finset.mem_union_right _
        ((rowForbidden_mk X.2 _ _).mpr ⟨ha,haa,hNe⟩))

end JSP960.BookPrivateCavity.SameM
