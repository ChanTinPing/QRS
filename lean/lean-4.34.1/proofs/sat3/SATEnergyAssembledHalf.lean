module

public import SATEnergyActualSoftMass
@[expose] public section

/-!
# Composing actual child histories into one physical marked half

Slot addresses are countable-code names, not indistinguishable copies.
The only local rejection is opposite simultaneous hits. Beyond that
test, the parent prepends the actual slot to each child's retained
address and writes the deterministic upward warning at the root.
-/
noncomputable section
open scoped Classical ENNReal
open MeasureTheory Filter Finset
namespace Response.SATModel.EnergyBridge

abbrev PhysicalChildIndex (p : WholeHalf) := Σ s : Bool, Fin (actualArm p s).1 × Bool

def physicalChildAddress (p : WholeHalf) (c : PhysicalChildIndex p) : HalfAddress :=
  (c.1,c.2.1.val,c.2.2)

theorem physicalChildAddress_injective (p : WholeHalf) : Function.Injective (physicalChildAddress p) := by
  rintro ⟨s,j,b⟩ ⟨s',j',b'⟩ h
  have hs : s=s' := congrArg Prod.fst h
  subst s'
  have hj : j=j' := Fin.ext (congrArg (fun c : HalfAddress => c.2.1) h)
  have hb : b=b' := congrArg (fun c : HalfAddress => c.2.2) h
  subst j'; subst b'
  rfl

abbrev ChildHistoryFamily (p : WholeHalf) := PhysicalChildIndex p → MarkedPath
abbrev ChildCodeFamily (p : WholeHalf) := PhysicalChildIndex p → TrueAddressCode

def indexedPhysicalHalf (p : WholeHalf) (c : PhysicalChildIndex p) : WholeHalf :=
  wholeChild (physicalChildAddress p c) p

def childCodesAt (p : WholeHalf) (d : ℕ) (r : ChildHistoryFamily p) : ChildCodeFamily p :=
  fun c => finiteWarningRead d (r c)

theorem childCodesAt_measurable (p : WholeHalf) (d : ℕ) : Measurable (childCodesAt p d) :=
  Measurable.of_eval (fun c => (finiteWarningRead_measurable d).comp (measurable_pi_apply c))

def rootArmCodesSafe (p : WholeHalf) (s : Bool) (S : ChildCodeFamily p) : Prop :=
  ∀ j : Fin (actualArm p s).1,¬ ([] ∈ S ⟨s,j,false⟩ ∧ [] ∈ S ⟨s,j,true⟩)

def rootCodesCompatible (p : WholeHalf) (S : ChildCodeFamily p) : Prop :=
  rootArmCodesSafe p true S ∨ rootArmCodesSafe p false S

def assembledWarning (p : WholeHalf) (S : ChildCodeFamily p) : Bool :=
  decide (¬rootArmCodesSafe p true S ∧ rootArmCodesSafe p false S)

def joinedCodes (p : WholeHalf) (w : Bool) (S : ChildCodeFamily p) : TrueAddressCode :=
  (if w then {[]} else ∅) ∪
    univ.biUnion (fun c : PhysicalChildIndex p =>
      (S c).image (List.cons (physicalChildAddress p c)))

@[simp] theorem nil_mem_joinedCodes (p : WholeHalf) (w : Bool) (S : ChildCodeFamily p) :
    [] ∈ joinedCodes p w S ↔ w = true := by
  have h : ([] : TapeAddress) ∉ univ.biUnion (fun c : PhysicalChildIndex p =>
      (S c).image (List.cons (physicalChildAddress p c))) := by
    simp
  cases w <;> simp [joinedCodes,h]

@[simp] theorem cons_mem_joinedCodes (p : WholeHalf) (w : Bool) (S : ChildCodeFamily p)
    (c : PhysicalChildIndex p) (a : TapeAddress) :
    physicalChildAddress p c :: a ∈ joinedCodes p w S ↔ a ∈ S c := by
  constructor
  · intro h
    rcases mem_union.mp h with h|h
    · cases w <;> simp at h
    · obtain ⟨e,_,he⟩ := mem_biUnion.mp h
      obtain ⟨b,hb,hbe⟩ := mem_image.mp he
      obtain ⟨hc,ha⟩ := List.cons.inj hbe
      rw [← (physicalChildAddress_injective p) hc,← ha]
      exact hb
  · intro ha
    exact mem_union_right _ (mem_biUnion.mpr ⟨c,mem_univ c,mem_image.mpr ⟨a,ha,rfl⟩⟩)

theorem rootJoinedCodes_safe (p : WholeHalf) (w : Bool) (S : ChildCodeFamily p) (s : Bool) :
    codeSafe p s (joinedCodes p w S) ↔ rootArmCodesSafe p s S := by
  constructor
  · intro h j
    have hj := h j.val j.isLt
    have hf := cons_mem_joinedCodes p w S ⟨s,j,false⟩ []
    have ht := cons_mem_joinedCodes p w S ⟨s,j,true⟩ []
    exact fun ha => hj ⟨hf.mpr ha.1,ht.mpr ha.2⟩
  · intro h j hj
    have hf := cons_mem_joinedCodes p w S ⟨s,⟨j,hj⟩,false⟩ []
    have ht := cons_mem_joinedCodes p w S ⟨s,⟨j,hj⟩,true⟩ []
    exact fun ha => h ⟨j,hj⟩ ⟨hf.mp ha.1,ht.mp ha.2⟩

theorem joinedCodes_trim (p : WholeHalf) (w : Bool) (S : ChildCodeFamily p) (d : ℕ) :
    trimAddressCode (d+1) (joinedCodes p w S) =
      joinedCodes p w (fun c => trimAddressCode d (S c)) := by
  ext a
  cases a with
  | nil => simp [trimAddressCode]
  | cons a l =>
    simp only [joinedCodes,trimAddressCode,mem_filter,mem_union,mem_biUnion,mem_univ,true_and,mem_image]
    have hn : a::l ∉ (if w then {[]} else (∅ : TrueAddressCode)) := by cases w <;> simp
    simp only [hn,false_or,List.length_cons,Nat.succ_le_succ_iff]
    constructor
    · rintro ⟨⟨c,k,hk,he⟩,hl⟩
      exact ⟨c,k,⟨hk,(List.cons.inj he).2 ▸ hl⟩,he⟩
    · rintro ⟨c,k,hk,he⟩
      exact ⟨⟨c,k,hk.1,he⟩,(List.cons.inj he).2 ▸ hk.2⟩

def assembledHalf (p : WholeHalf) (r : ChildHistoryFamily p) : MarkedPath
  | 0 => (p,if assembledWarning p (childCodesAt p 0 r) then {[]} else ∅)
  | d+1 => (p,joinedCodes p (assembledWarning p (childCodesAt p 0 r)) (childCodesAt p d r))

set_option maxHeartbeats 800000 in
theorem assembledHalf_measurable (p : WholeHalf) : Measurable (assembledHalf p) := by
  apply Measurable.of_eval
  intro d
  cases d with
  | zero =>
    exact measurable_const.prodMk ((Measurable.of_discrete
      (f := fun S : ChildCodeFamily p => if assembledWarning p S then {[]} else ∅)).comp
        (childCodesAt_measurable p 0))
  | succ d =>
    let f : ChildCodeFamily p × ChildCodeFamily p → TrueAddressCode :=
      fun x => joinedCodes p (assembledWarning p x.1) x.2
    let g : ChildHistoryFamily p → ChildCodeFamily p × ChildCodeFamily p :=
      fun x => (childCodesAt p 0 x,childCodesAt p d x)
    have hf : Measurable f := measurable_of_countable _
    have hg : Measurable g := (childCodesAt_measurable p 0).prodMk (childCodesAt_measurable p d)
    change Measurable (fun x : ChildHistoryFamily p => (p,f (g x)))
    exact measurable_const.prodMk (hf.comp hg)

theorem assembledHalf_coherent (p : WholeHalf) (r : ChildHistoryFamily p)
    (hr : ∀ c,completeCodeCoherent (r c)) :
    completeCodeCoherent (assembledHalf p r) := by
  intro d
  constructor
  · cases d <;> rfl
  · cases d with
    | zero =>
      ext a
      cases a with
      | nil => cases h : assembledWarning p (childCodesAt p 0 r) <;> simp [assembledHalf,trimAddressCode,h]
      | cons h t => cases hw : assembledWarning p (childCodesAt p 0 r) <;> simp [assembledHalf,trimAddressCode,hw]
    | succ d =>
      simp only [assembledHalf,joinedCodes_trim]
      congr 1
      funext c
      exact (hr c d).2

theorem assembledHalf_warning_child (p : WholeHalf) (r : ChildHistoryFamily p)
    (c : PhysicalChildIndex p) (a : TapeAddress) :
    warningRead (assembledHalf p r) (physicalChildAddress p c :: a) = warningRead (r c) a := by
  unfold warningRead
  simp only [List.length_cons,assembledHalf,childCodesAt,finiteWarningRead,cons_mem_joinedCodes]

#print axioms joinedCodes_trim
#print axioms assembledHalf_coherent
#print axioms assembledHalf_warning_child
end Response.SATModel.EnergyBridge
