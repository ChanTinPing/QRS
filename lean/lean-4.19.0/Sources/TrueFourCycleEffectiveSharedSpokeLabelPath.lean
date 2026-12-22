module

public import TrueFourCycleEffectiveSharedSpokeDyson
public import TrueFourCycleEffectiveFactorPathConvolution
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Matrix Finset
open scoped BigOperators
noncomputable section

abbrev EffectiveSpokePathLength (p q : ℕ) := p+1+(q+1)

def effectiveSpokeAssemble {I : Type*} {p q : ℕ}
    (u v w : I) (x : Fin p→I) (y : Fin q→I) :
    Fin (EffectiveSpokePathLength p q+1)→I := fun i=>
  if hi : i.val≤p then effectiveConsVertex u x ⟨i.val,by omega⟩
  else if hM : i.val=p+1 then w
  else effectiveConsVertex v y ⟨i.rev.val,by
    rw [Fin.val_rev]
    dsimp [EffectiveSpokePathLength] at *
    have := i.isLt
    dsimp [EffectiveSpokePathLength] at this
    omega⟩

theorem effective_spoke_assemble_left {I : Type*} {p q : ℕ}
    (u v w : I) (x : Fin p→I) (y : Fin q→I) (i : Fin (p+1)) :
    effectiveSpokeAssemble u v w x y ⟨i.val,by
      have := i.isLt
      dsimp [EffectiveSpokePathLength]
      omega⟩ = effectiveConsVertex u x i := by
  unfold effectiveSpokeAssemble
  rw [dite_eq_left (by have := i.isLt; dsimp; omega)]

theorem effective_spoke_assemble_middle {I : Type*} {p q : ℕ}
    (u v w : I) (x : Fin p→I) (y : Fin q→I) :
    effectiveSpokeAssemble u v w x y ⟨p+1,by dsimp [EffectiveSpokePathLength]; omega⟩=w := by
  unfold effectiveSpokeAssemble
  have hh : ¬p+1≤p := by omega
  simp [hh]

theorem effective_spoke_assemble_right {I : Type*} {p q : ℕ}
    (u v w : I) (x : Fin p→I) (y : Fin q→I) (i : Fin (q+1)) :
    effectiveSpokeAssemble u v w x y ((⟨i.val,by
      have := i.isLt
      dsimp [EffectiveSpokePathLength]
      omega⟩ : Fin (EffectiveSpokePathLength p q+1)).rev) = effectiveConsVertex v y i := by
  let k : Fin (EffectiveSpokePathLength p q+1) := ⟨i.val,by
    have := i.isLt
    dsimp [EffectiveSpokePathLength]
    omega⟩
  change effectiveSpokeAssemble u v w x y k.rev=_
  have hlt : p+1<k.rev.val := by
    rw [Fin.val_rev]
    have := i.isLt
    dsimp [k,EffectiveSpokePathLength]
    omega
  rw [effectiveSpokeAssemble,dite_eq_right (by omega),dite_eq_right (by omega)]
  simp only [Fin.rev_rev]
  rfl

#print axioms effective_spoke_assemble_right
end
end JSP960.TrueFourCycle
