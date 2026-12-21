module

public import SATEnergyActualClauseWords
public import SATEnergyPhysicalMarkedEdgeLaw
public import SATEnergyActualDegreeTail
public import SATEnergyActualSoftReflectionLaw
@[expose] public section

/-! Literal edge symbols at actual variable socket addresses. Delete only
the named occurrence, preserving ordered children. The deleted variable
half is oriented towards this edge, not towards an artificial old stem.
The clause reverse mark is a conjunction of its two remaining children,
and no other warning bits are made public in this socket symbol. -/
noncomputable section
open scoped Classical ENNReal
open MeasureTheory Filter
namespace Response.SATModel.EnergyBridge

def removeClausePort (j : ℕ) : CountedReport WholeClauseHalf→CountedReport WholeClauseHalf
  | ⟨0,a⟩ => ⟨0,a⟩
  | ⟨n+1,a⟩ => if h : j<n+1 then ⟨n,Fin.removeNth ⟨j,h⟩ a⟩ else ⟨n+1,a⟩

theorem removeClausePort_measurable (j : ℕ) : Measurable (removeClausePort j) := by
  apply measurable_of_sigma_components
  intro k
  cases k with
  | zero => exact measurable_sigma_mk_of 0
  | succ k =>
      by_cases h : j<k+1
      · let c : Fin (k+1) := ⟨j,h⟩
        have he : (fun x : Fin (k+1)→WholeClauseHalf=>removeClausePort j ⟨k+1,x⟩)=
          fun x=>⟨k,Fin.removeNth c x⟩ := by funext x; rw [removeClausePort,dite_eq_left h]
        rw [he]
        exact (measurable_sigma_mk_of k).comp
          (Measurable.of_eval (fun i=>measurable_pi_apply (c.succAbove i)))
      · have he : (fun x : Fin (k+1)→WholeClauseHalf=>removeClausePort j ⟨k+1,x⟩)=
          Sigma.mk (β:=fun k=>Fin k→WholeClauseHalf) (k+1) := by
            funext x; rw [removeClausePort,dite_eq_right h]
        rw [he]
        exact measurable_sigma_mk_of (k+1)

def rawClauseAt (j : ℕ) (a : CountedReport WholeClauseHalf) : WholeClauseHalf :=
  (pickCounted phantomWindow j false a,pickCounted phantomWindow j true a)

theorem rawClauseAt_measurable (j : ℕ) : Measurable (rawClauseAt j) :=
  (pickCounted_measurable phantomWindow j false).prodMk (pickCounted_measurable phantomWindow j true)

def originalSignArm (p : WholeStar) (s : Bool) : CountedReport WholeClauseHalf :=
  if s then p.1 else p.2

theorem originalSignArm_measurable (s : Bool) : Measurable (fun p=>originalSignArm p s) := by
  cases s
  · exact measurable_snd
  · exact measurable_fst

def variablePortBare (s : Bool) (j : ℕ) (p : WholeStar) : BareTriple :=
  (gatherStar (originalSignArm p (!s),removeClausePort j (originalSignArm p s)),
    rawClauseAt j (originalSignArm p s))

theorem variablePortBare_measurable (s : Bool) (j : ℕ) : Measurable (variablePortBare s j) :=
  (gatherStar_measurable.comp ((originalSignArm_measurable (!s)).prodMk
    ((removeClausePort_measurable j).comp (originalSignArm_measurable s)))).prodMk
    ((rawClauseAt_measurable j).comp (originalSignArm_measurable s))

abbrev RootVariableWorld := WholeStar×MarkedPath

def namedRootClauseHit (s : Bool) (j : ℕ) (r : MarkedPath) : Bool :=
  warningRead r [(s,j,false)] && warningRead r [(s,j,true)]

theorem namedRootClauseHit_measurable (s : Bool) (j : ℕ) : Measurable (namedRootClauseHit s j) :=
  (measurable_of_finite (fun b : Bool×Bool=>b.1 && b.2)).comp
    ((warningRead_measurable [(s,j,false)]).prodMk (warningRead_measurable [(s,j,true)]))

def previousArmSafe (s : Bool) (skip : Option ℕ) (w : RootVariableWorld) : Prop :=
  ∀ j : ℕ,j < (originalSignArm w.1 s).1 → some j ≠ skip → namedRootClauseHit s j w.2=false

theorem previousArmSafe_measurable (s : Bool) (skip : Option ℕ) :
    MeasurableSet {w | previousArmSafe s skip w} := by
  refine (Measurable.forall (fun j : ℕ => ?_)).setOf
  have hCount : Measurable (fun w : RootVariableWorld => j < (originalSignArm w.1 s).1) :=
    (measurable_of_countable (fun n : ℕ=>j<n)).comp
      (countedDegreeNat_measurable.comp ((originalSignArm_measurable s).comp measurable_fst))
  have hHit : Measurable (fun w : RootVariableWorld => namedRootClauseHit s j w.2=false) :=
    ((namedRootClauseHit_measurable s j).comp measurable_snd).eq measurable_const
  exact hCount.imp (measurable_const.imp hHit)

def variablePortBits (s : Bool) (j : ℕ) (w : RootVariableWorld) : Bool×Bool :=
  (decide (¬ previousArmSafe (!s) none w ∧ previousArmSafe s (some j) w),namedRootClauseHit s j w.2)

theorem variablePortBits_measurable (s : Bool) (j : ℕ) : Measurable (variablePortBits s j) := by
  have hS := (previousArmSafe_measurable (!s) none).compl.inter (previousArmSafe_measurable s (some j))
  have hb : Measurable (fun w : RootVariableWorld =>
      if ¬ previousArmSafe (!s) none w ∧ previousArmSafe s (some j) w then true else false) :=
    Measurable.ite hS measurable_const measurable_const
  have hd : Measurable (fun w : RootVariableWorld =>
      decide (¬ previousArmSafe (!s) none w ∧ previousArmSafe s (some j) w)) := by
    convert hb using 1
    funext w
    by_cases h : ¬ previousArmSafe (!s) none w ∧ previousArmSafe s (some j) w <;> simp [h]
  have hh : Measurable (fun w : RootVariableWorld => namedRootClauseHit s j w.2) :=
    (namedRootClauseHit_measurable s j).comp measurable_snd
  exact hd.prodMk hh

def variablePortSymbol (d : ℕ) (s : Bool) (j : ℕ) (w : RootVariableWorld) : SignedLiteralEdgeReport d :=
  (s,(fun k =>
      let p := variablePortBare s j w.1
      (readBareShape k.val (p.1 k.val),readBareShape k.val (p.2.1 k.val),readBareShape k.val (p.2.2 k.val))),
    variablePortBits s j w)

theorem variablePortSymbol_measurable (d : ℕ) (s : Bool) (j : ℕ) : Measurable (variablePortSymbol d s j) := by
  refine measurable_const.prodMk ((Measurable.of_eval (fun k : Fin (d+1)=>?_)).prodMk
    (variablePortBits_measurable s j))
  let r : WholeHalf→BareShape k.val := fun p=>readBareShape k.val (p k.val)
  have hr : Measurable r := (readBareShape_measurable k.val).comp (measurable_pi_apply k.val)
  exact ((hr.comp measurable_fst).prodMk ((hr.comp (measurable_fst.comp measurable_snd)).prodMk
    (hr.comp (measurable_snd.comp measurable_snd)))).comp ((variablePortBare_measurable s j).comp measurable_fst)

#print axioms variablePortBare_measurable
#print axioms variablePortSymbol_measurable
end Response.SATModel.EnergyBridge
