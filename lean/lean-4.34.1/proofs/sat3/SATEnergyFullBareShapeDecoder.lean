module

public import SATEnergyShapeStreamDecoder
public import SATEnergyActualSelectedStar
@[expose] public section

/-! Extend scalar stationary endogeny to the entire genuine bare environment.
A finite frame has its counted signed shape plus finitely many leaf fields,
and every actual child again follows the same stationary law in the AE
sense. Thus there is no extra real-valued latent state in the limit of
the increasing shape reports. -/
noncomputable section
open scoped Classical ENNReal
open MeasureTheory Filter Response.ER
namespace Response.SATModel.EnergyBridge

def rebuildBareStep (n : ℕ) (r : BareShapeStream→FieldWindow n)
    (w : BareShape (n+1)) (s : BareShapeStream) : FieldWindow (n+1) :=
  (⟨w.1.1,fun i => (r (childBareStream (true,i.val,false) s),r (childBareStream (true,i.val,true) s))⟩,
   ⟨w.2.1,fun i => (r (childBareStream (false,i.val,false) s),r (childBareStream (false,i.val,true) s))⟩)

theorem rebuildBareStep_measurable (n : ℕ) {r : BareShapeStream→FieldWindow n} (hr : Measurable r) :
    Measurable (fun p : BareShape (n+1) × BareShapeStream => rebuildBareStep n r p.1 p.2) := by
  let _ : MeasurableSingletonClass (BareShape (n+1)) := bareShape_singleton (n+1)
  apply measurable_from_prod_countable_right
  intro w
  refine ((measurable_sigma_mk_of w.1.1).comp (Measurable.of_eval (fun i : Fin w.1.1 => ?_))).prodMk
    ((measurable_sigma_mk_of w.2.1).comp (Measurable.of_eval (fun i : Fin w.2.1 => ?_)))
  · exact (hr.comp (childBareStream_measurable (true,i.val,false))).prodMk
      (hr.comp (childBareStream_measurable (true,i.val,true)))
  · exact (hr.comp (childBareStream_measurable (false,i.val,false))).prodMk
      (hr.comp (childBareStream_measurable (false,i.val,true)))

def rebuildBare (g : BareShapeStream→UnitInterval) : (n : ℕ)→BareShapeStream→FieldWindow n
  | 0,s => g s
  | n+1,s => rebuildBareStep n (rebuildBare g n) (s (n+1)) s

theorem rebuildBare_measurable {g : BareShapeStream→UnitInterval} (hg : Measurable g) (n : ℕ) :
    Measurable (rebuildBare g n) := by
  induction n with
  | zero => exact hg
  | succ n ih =>
      exact (rebuildBareStep_measurable n ih).comp ((measurable_pi_apply (n+1)).prodMk measurable_id)

def frameArmCount (n : ℕ) (s : Bool) (w : FieldWindow (n+1)) : ℕ :=
  (if s then w.1 else w.2).1

theorem frameArmCount_coherent (n : ℕ) (s : Bool) (p : WholeHalf) (hp : windowCoherent p) :
    frameArmCount n s (p (n+1)) = (actualArm p s).1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
      have h := congrArg (frameArmCount n s) (hp (n+1))
      have h' : frameArmCount n s (coarseWindow (n+1) (p (n+2))) =
          frameArmCount (n+1) s (p (n+2)) := by
        cases s <;> rfl
      exact (h.symm.trans ih) |> fun e => h'.symm.trans e

theorem rebuildBareStep_true (n : ℕ) (r : BareShapeStream→FieldWindow n)
    (p : WholeHalf) (hp : windowCoherent p)
    (hr : ∀ c : PhysicalChildIndex p,r (literalBareStream (indexedPhysicalHalf p c))=indexedPhysicalHalf p c n) :
    rebuildBareStep n r (literalBareStream p (n+1)) (literalBareStream p)=p (n+1) := by
  have h (s b : Bool) (i : Fin (frameArmCount n s (p (n+1)))) :
      r (childBareStream (s,i.val,b) (literalBareStream p)) =
        pickCounted (phantomWindow n) i.val b (if s then (p (n+1)).1 else (p (n+1)).2) := by
    rw [childBareStream_true]
    let c : PhysicalChildIndex p := ⟨s,⟨i.val,(frameArmCount_coherent n s p hp) ▸ i.isLt⟩,b⟩
    exact hr c
  generalize he : p (n+1)=w
  have hb := h
  rw [he] at hb
  rcases w with ⟨⟨l,F⟩,⟨k,G⟩⟩
  change rebuildBareStep n r (readBareShape (n+1) (p (n+1))) _ = ⟨⟨l,F⟩,⟨k,G⟩⟩
  rw [he]
  apply Prod.ext
  · apply congrArg (Sigma.mk l)
    funext i
    apply Prod.ext
    · have e := hb true false i
      change r (childBareStream (true,i.val,false) (literalBareStream p)) =
        pickCounted (phantomWindow n) i.val false ⟨l,F⟩ at e
      have hi : i.val < l := i.isLt
      have hidx : (⟨i.val,hi⟩ : Fin l) = i := Fin.ext rfl
      simpa [pickCounted,hi,hidx] using e
    · have e := hb true true i
      change r (childBareStream (true,i.val,true) (literalBareStream p)) =
        pickCounted (phantomWindow n) i.val true ⟨l,F⟩ at e
      have hi : i.val < l := i.isLt
      have hidx : (⟨i.val,hi⟩ : Fin l) = i := Fin.ext rfl
      simpa [pickCounted,hi,hidx] using e
  · apply congrArg (Sigma.mk k)
    funext i
    apply Prod.ext
    · have e := hb false false i
      change r (childBareStream (false,i.val,false) (literalBareStream p)) =
        pickCounted (phantomWindow n) i.val false ⟨k,G⟩ at e
      have hi : i.val < k := i.isLt
      have hidx : (⟨i.val,hi⟩ : Fin k) = i := Fin.ext rfl
      simpa [pickCounted,hi,hidx] using e
    · have e := hb false true i
      change r (childBareStream (false,i.val,true) (literalBareStream p)) =
        pickCounted (phantomWindow n) i.val true ⟨k,G⟩ at e
      have hi : i.val < k := i.isLt
      have hidx : (⟨i.val,hi⟩ : Fin k) = i := Fin.ext rfl
      simpa [pickCounted,hi,hidx] using e

theorem rebuildBare_true {g : BareShapeStream→UnitInterval} (hg : Measurable g)
    (hG : ∀ᵐ p ∂wholeBareLaw,g (literalBareStream p)=p 0) (n : ℕ) :
    ∀ᵐ p ∂wholeBareLaw,rebuildBare g n (literalBareStream p)=p n := by
  induction n with
  | zero => exact hG
  | succ n ih =>
      have hm : MeasurableSet {p : WholeHalf | rebuildBare g n (literalBareStream p)=p n} :=
        measurableSet_eq_fun ((rebuildBare_measurable hg n).comp literalBareStream_measurable) (measurable_pi_apply n)
      filter_upwards [wholeBareLaw_coherent,actualChildren_preserve_ae hm ih] with p hp hc
      exact rebuildBareStep_true n (rebuildBare g n) p hp hc

theorem actual_whole_bare_shape_decoder :
    ∃ g : BareShapeStream→WholeHalf,Measurable g ∧
      ∀ᵐ p ∂wholeBareLaw,g (literalBareStream p)=p := by
  obtain ⟨g,hg,hG⟩ := actual_stationary_root_shape_decoder
  let R : BareShapeStream→WholeHalf := fun s n=>rebuildBare g n s
  refine ⟨R,Measurable.of_eval (rebuildBare_measurable hg),?_⟩
  filter_upwards [ae_all_iff.2 (rebuildBare_true hg hG)] with p hp
  exact funext hp

#print axioms rebuildBareStep_true
#print axioms actual_whole_bare_shape_decoder
end Response.SATModel.EnergyBridge
