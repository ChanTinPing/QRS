module

public import SATEnergyFixedWindowObserveR
@[expose] public section

/-! Exact zero-depth public word, in the same order as the true
variable. The argument works for either sign of the designated slot. -/
noncomputable section
open scoped Classical ENNReal ProbabilityTheory
open MeasureTheory Filter Set Response.ER
set_option Elab.async false
set_option maxHeartbeats 530000
namespace Response.SATModel.EnergyBridge.WindowTrace.FixedBank.Palm
open RepairClockInput StreamTest

open ReverseReport ReverseReport.Cavity

theorem length_grow (s : Bool) (w : LiteralEdgeWorld) (i : Slot w.1.1) :
    lengthR s (grow w i) = sizes w.1.1 false + sizes w.1.1 true + 1 := by
  cases s
  · change sizes w.1.1 false+1+sizes w.1.1 true = _
    omega
  · change sizes w.1.1 true+(sizes w.1.1 false+1) = _
    omega

theorem slot_order (s : Bool) (p : WholeHalf) (i : Slot p) (c : PhysicalClauseIndex p) :
    slotV s p i c = (Order.palm (N:=sizes p) (!s) i (some c)).val :=
  Order.good _ c.1 c.2.val c.2.isLt

theorem point_order (s : Bool) (w : LiteralEdgeWorld) (i : Slot w.1.1) :
    addrR s (grow w i) i.val = (Order.palm (N:=sizes w.1.1) (!s) i none).val := by
  rw [Order.palm_entry]
  cases s <;> rfl

theorem flag_zero (x : Cavity.Flag) :
    (flagView x).val 0 = (x.1,(defaultSignedEdge 0).2.1,x.2.2) := by
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  funext j
  fin_cases j
  rfl

theorem observe_zero {w : LiteralEdgeWorld} (hw : sceneMatches w)
    (he : appendedOppositeEdgeBare (recoverDeletedInput w.1) = w.1)
    (s : Bool) (i : Slot w.1.1) (z : Option (PhysicalClauseIndex w.1.1)) :
    (streamR s (grow w i) (Order.palm (N:=sizes w.1.1) (!s) i z).val).val 0 =
      (match z with
      | none => entryV s (R w.2).2 w.2.1
      | some c => leafV s (R w.2).2 w.1.1 w.2.1 c) := by
  rcases z with _|c
  · refine (congrArg (fun j => (streamR s (grow w i) j).val 0) (point_order s w i).symm).trans ?_
    rw [observe_entry s hw he]
    exact flag_zero (flag (w,s))
  · refine (congrArg (fun j => (streamR s (grow w i) j).val 0) (slot_order s w.1.1 i c).symm).trans ?_
    rw [observe_child,flag_zero]
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext (grow_out hw i c.1 (position i c)) ?_))
    rcases c with ⟨a,j⟩
    cases a
    · exact grow_hit_same w i j
    · exact grow_hit_other w i j

theorem sheet_generic {N : Bool → ℕ} (e : Order N) (z : Option (Arm N) → X 0)
    (s : Bool) (v : RootVariableWorld) (h : lengthR s v = N false + N true + 1)
    (H : ∀ a, (streamR s v (e a).val).val 0 = z a) :
    namedR s 0 (v,(e none).val) = Order.assemble e z := by
  let n := N false + N true + 1
  have hw : roster s 0 v = ⟨n,fun j => z (e.symm j)⟩ := by
    have hand (a) : (roster s 0 v).2 (Fin.cast h.symm (e a)) = z a := by
      have hh := congrArg atPortLabel (namedR_live s 0 v (Fin.cast h.symm (e a)))
      exact hh.symm.trans (H a)
    refine Sigma.ext h ?_
    have ext {a b : ℕ} (k : a=b) (f : Fin a → X 0) (g : Fin b → X 0)
        (hfg : ∀ j, f (Fin.cast k.symm j) = g j) : HEq f g := by
      subst b
      exact heq_of_eq (funext hfg)
    refine ext h _ _ ?_
    intro j
    have he := hand (e.symm j)
    rw [e.apply_symm_apply] at he
    exact he
  have u := namedR_live s 0 v (Fin.cast h.symm (e none))
  refine u.trans ?_
  have aux (p : CountedReport (X 0)) (hp : p = ⟨n,fun j => z (e.symm j)⟩)
      (j : Fin p.1) (hj : j.val=(e none).val) :
      (⟨p,j⟩ : Word) = Order.assemble e z := by
    subst p
    exact congrArg (fun a : Fin n => (⟨⟨n,fun j => z (e.symm j)⟩,a⟩ : Word)) (Fin.ext hj)
  exact aux _ hw _ rfl

theorem sheet {w : LiteralEdgeWorld} (hw : sceneMatches w)
    (he : appendedOppositeEdgeBare (recoverDeletedInput w.1) = w.1)
    (s : Bool) (i : Slot w.1.1) :
    namedR s 0 (grow w i,addrR s (grow w i) i.val) = wordV s (R w.2).2 w.1.1 w.2.1 i := by
  rw [point_order]
  refine sheet_generic _ _ _ _ (length_grow s w i) ?_
  rintro (_|c)
  · exact observe_zero hw he s i none
  · exact observe_zero hw he s i (some c)

#print axioms sheet
end Response.SATModel.EnergyBridge.WindowTrace.FixedBank.Palm
end
