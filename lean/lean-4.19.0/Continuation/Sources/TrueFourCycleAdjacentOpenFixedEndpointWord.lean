module

-- Source-only: exact same-start word pricing on the actual physical endpoint fibre.
public import TrueFourCycleAdjacentOpenNominatedPayment
public import TrueFourCycleAdjacentOpenPhysicalBadPairs
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset MeasureTheory JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookJointSurvival JSP960.BookPrivateCavity
open scoped BigOperators Classical
noncomputable section
variable {I : Type*}

/-- The last item of a word is the initial item when there are no moves. -/
theorem adjacent_target_last_physical {L : ℕ} (z : I) (W : Fin L→I) :
    (Fin.cons (α:=fun _ : Fin (L+1)=>I) z W) (Fin.last L)=effectiveWalkTarget z W := by
  cases L with
  | zero => rfl
  | succ L =>
    change (Fin.cons (α:=fun _ : Fin (L+1+1)=>I) z W) (Fin.last L).succ=W (Fin.last L)
    exact Fin.cons_succ _ _ _

/-- A fixed physical left endpoint is not summed, and the right
endpoint is just the terminal-state indicator on the same word. -/
def adjacent_fixed_word_equiv {L : ℕ} (u v : I) :
    {W : Fin L→I // effectiveWalkTarget u W=v} ≃
      {x : Fin (L+1)→I // x 0=u ∧ x (Fin.last L)=v} where
  toFun W := ⟨Fin.cons u W.val,Fin.cons_zero _ _,(adjacent_target_last_physical u W.val).trans W.property⟩
  invFun x := by
    have h : Fin.cons u (Fin.tail x.val)=x.val :=
      (congrArg (fun a : I=>Fin.cons a (Fin.tail x.val)) x.property.1.symm).trans
        (Fin.cons_self_tail x.val)
    refine ⟨Fin.tail x.val,?_⟩
    rw [←adjacent_target_last_physical,h]
    exact x.property.2
  left_inv W := by
    apply Subtype.ext
    funext i
    exact Fin.cons_succ (α:=fun _ : Fin (L+1)=>I) u W.val i
  right_inv x := Subtype.ext
    ((congrArg (fun a : I=>Fin.cons a (Fin.tail x.val)) x.property.1.symm).trans
      (Fin.cons_self_tail x.val))

def adjacent_physical_fixed_word_equiv {L : ℕ} (g : Graph) (v : GraphVertex g)
    (hSort : ∀ e∈g.toFinset,e.1<e.2) (u w : effectivePhysicalSpoke g v) :
    {W : Fin L→effectivePhysicalSpoke g v // effectiveWalkTarget u W=w} ≃
      AdjacentEndpointFunctions g v L (offEndpoint v.val u.val.val) (offEndpoint v.val w.val.val) :=
  (adjacent_fixed_word_equiv u w).trans
    { toFun := fun x=>⟨x.val,congrArg (fun a : effectivePhysicalSpoke g v=>
          offEndpoint v.val a.val.val) x.property.1,
        congrArg (fun a : effectivePhysicalSpoke g v=>offEndpoint v.val a.val.val) x.property.2⟩
      invFun := fun x=>⟨x.val,effective_physical_offendpoint_injective g v hSort x.property.1,
        effective_physical_offendpoint_injective g v hSort x.property.2⟩
      left_inv := fun _=>Subtype.ext rfl
      right_inv := fun _=>Subtype.ext rfl }

/-- Reindex the true endpoint fibre once. In subsequent unsigned
pricing the positivity bounds can drop the terminal equality, but do
not relax or add a sum over the first endpoint. -/
theorem adjacent_physical_fixed_word_sum {L : ℕ} (g : Graph) (v : GraphVertex g)
    (hSort : ∀ e∈g.toFinset,e.1<e.2) (u w : effectivePhysicalSpoke g v)
    (F : (Fin (L+1)→effectivePhysicalSpoke g v)→ℝ) :
    (∑ x : AdjacentEndpointFunctions g v L (offEndpoint v.val u.val.val) (offEndpoint v.val w.val.val),
      F x.val) =
    ∑ W : Fin L→effectivePhysicalSpoke g v,if effectiveWalkTarget u W=w then
      F (Fin.cons u W) else 0 := by
  classical
  let e := adjacent_physical_fixed_word_equiv (L:=L) g v hSort u w
  rw [←Equiv.sum_comp e]
  change (∑ W : {W : Fin L→effectivePhysicalSpoke g v // effectiveWalkTarget u W=w},
    F (Fin.cons (α:=fun _ : Fin (L+1)=>effectivePhysicalSpoke g v) u W.val))=_
  rw [←Finset.sum_filter]
  exact (Finset.sum_subtype (p:=fun W : Fin L→effectivePhysicalSpoke g v=>effectiveWalkTarget u W=w)
    _ (fun _=>by simp) (fun W=>F (Fin.cons u W))).symm

#print axioms adjacent_physical_fixed_word_sum
end
end JSP960.TrueFourCycle
