module

-- Source-only: the repeat/chord test reads exact physical slots through the word chart.
public import TrueFourCycleAdjacentOpenPositiveBlockAppend
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset
open scoped BigOperators Classical
noncomputable section
variable {I : Type*}

/-- Only a coordinate reindex: all old labels, the nominated new label,
and every remaining label are retained. -/
def adjacentMarkedBlockEquiv (p q r : ℕ) :
    (Fin p→I) × ((Fin q→I) × (I × (Fin r→I))) ≃
      (Fin (p+(q+(r+1)))→I) :=
  (Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.refl _)
    (Fin.consEquiv (fun _ : Fin (r+1)=>I)))).trans
    ((Equiv.prodCongr (Equiv.refl _) (Fin.appendEquiv q (r+1))).trans
      (Fin.appendEquiv p (q+(r+1))))

theorem adjacent_marked_block_equiv_apply {p q r : ℕ}
    (a : Fin p→I) (b : Fin q→I) (y : I) (w : Fin r→I) :
    adjacentMarkedBlockEquiv p q r (a,b,y,w) =
      Fin.append a (Fin.append b (Fin.cons (α:=fun _ : Fin (r+1)=>I) y w)) := rfl

/-- Earlier label, immediate predecessor, and nominated arrival are
read at positions p, p+q, and p+q+1, in the original full word. The
default z for an empty prefix belongs to the word, not an independent draw. -/
theorem adjacent_marked_block_exact_labels {p q r : ℕ}
    (z y : I) (a : Fin p→I) (b : Fin q→I) (w : Fin r→I) :
    let X := Fin.cons (α:=fun _ : Fin (p+(q+(r+1))+1)=>I) z (adjacentMarkedBlockEquiv p q r (a,b,y,w))
    X ⟨p,by omega⟩ = effectiveWalkTarget z a ∧
    X ⟨p+q,by omega⟩ = effectiveWalkTarget (effectiveWalkTarget z a) b ∧
    X ⟨p+q+1,by omega⟩ = y := by
  intro X
  let W := Fin.cons (α:=fun _ : Fin (r+1)=>I) y w
  let j : Fin (p+(q+(r+1))) := Fin.natAdd p (Fin.natAdd q (0:Fin (r+1)))
  let j₀ : Fin (p+(q+(r+1))) := Fin.natAdd p (0:Fin (q+(r+1)))
  have hp : j₀.castSucc = ⟨p,by omega⟩ := Fin.ext (by
    simp only [j₀,Fin.val_castSucc,Fin.val_natAdd,Fin.val_zero,Nat.add_zero])
  have hq : j.castSucc = ⟨p+q,by omega⟩ := Fin.ext (by
    simp only [j,Fin.val_castSucc,Fin.val_natAdd,Fin.val_zero,Nat.add_zero])
  have hr : j.succ = ⟨p+q+1,by omega⟩ := Fin.ext (by
    simp only [j,Fin.val_succ,Fin.val_natAdd,Fin.val_zero,Nat.add_zero])
  refine ⟨?_,?_,?_⟩
  · rw [←hp]
    change (Fin.cons (α:=fun _ : Fin (p+(q+(r+1))+1)=>I) z (Fin.append a (Fin.append b W)))
      (Fin.natAdd p (0:Fin (q+(r+1)))).castSucc = _
    rw [adjacent_predecessor_append_right,Fin.castSucc_zero,Fin.cons_zero]
  · rw [←hq]
    change (Fin.cons (α:=fun _ : Fin (p+(q+(r+1))+1)=>I) z (Fin.append a (Fin.append b W)))
      (Fin.natAdd p (Fin.natAdd q (0:Fin (r+1)))).castSucc = _
    rw [adjacent_predecessor_append_right,adjacent_predecessor_append_right,
      Fin.castSucc_zero,Fin.cons_zero]
  · rw [←hr]
    change (Fin.cons (α:=fun _ : Fin (p+(q+(r+1))+1)=>I) z (Fin.append a (Fin.append b W)))
      (Fin.natAdd p (Fin.natAdd q (0:Fin (r+1)))).succ = _
    rw [Fin.cons_succ,Fin.append_right,Fin.append_right]
    rfl

/-- In the proper chord sector p< p+q before the chosen arrival. Genuine
injectivity therefore pays the old-label distinction, not an extra event. -/
theorem adjacent_injective_marked_predecessor_distinct {p q r : ℕ}
    (z y : I) (a : Fin p→I) (b : Fin q→I) (w : Fin r→I) (hq : 0<q)
    (hI : Function.Injective (Fin.cons (α:=fun _ : Fin (p+(q+(r+1))+1)=>I) z (adjacentMarkedBlockEquiv p q r (a,b,y,w)))) :
    effectiveWalkTarget (effectiveWalkTarget z a) b ≠ effectiveWalkTarget z a := by
  have h := adjacent_marked_block_exact_labels z y a b w
  dsimp only at h
  intro hh
  have hEq := hI (h.2.1.trans (hh.trans h.1.symm))
  have hVal : p+q=p := congrArg Fin.val hEq
  omega

#print axioms adjacent_marked_block_exact_labels
#print axioms adjacent_injective_marked_predecessor_distinct
end
end JSP960.TrueFourCycle
