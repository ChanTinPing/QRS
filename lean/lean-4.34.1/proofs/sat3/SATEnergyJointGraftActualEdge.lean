module

public import SATEnergyRecoverPhysicalBareStar
public import SATEnergyActualVariablePort
@[expose] public section

/-! Measurable simultaneous graft. Its tape computation uses only the
two degrees and the literal child addresses; the actual real bare
windows are carried through separately. -/
noncomputable section
open scoped Classical ENNReal BigOperators
open MeasureTheory Filter Finset
namespace Response.SATModel.EnergyBridge

def codeFamilyFrom (p : WholeHalf) (F : HalfAddress→TrueAddressCode) : ChildCodeFamily p :=
  fun i=>F (physicalChildAddress p i)

theorem codeFamilyFrom_rootSafe_count (p q : WholeHalf)
    (h : ∀ s,(actualArm p s).1=(actualArm q s).1)
    (s : Bool) (F : HalfAddress→TrueAddressCode) :
    rootArmCodesSafe p s (codeFamilyFrom p F) ↔ rootArmCodesSafe q s (codeFamilyFrom q F) := by
  constructor
  · intro H j
    exact H (Fin.cast (h s).symm j)
  · intro H j
    exact H (Fin.cast (h s) j)

def childAddressCast (p q : WholeHalf) (h : ∀ s,(actualArm p s).1=(actualArm q s).1) :
    PhysicalChildIndex p ≃ PhysicalChildIndex q :=
  Equiv.sigmaCongrRight (fun s => (finCongr (h s)).prodCongr (Equiv.refl _))

theorem childAddressCast_address (p q : WholeHalf)
    (h : ∀ s,(actualArm p s).1=(actualArm q s).1) (i : PhysicalChildIndex p) :
    physicalChildAddress q (childAddressCast p q h i)=physicalChildAddress p i := rfl

theorem codeFamilyFrom_join_count (p q : WholeHalf)
    (h : ∀ s,(actualArm p s).1=(actualArm q s).1)
    (Z : Bool) (F : HalfAddress→TrueAddressCode) :
    joinedCodes p Z (codeFamilyFrom p F)=joinedCodes q Z (codeFamilyFrom q F) := by
  let e := childAddressCast p q h
  have H :
      univ.biUnion (fun i : PhysicalChildIndex p =>
        (F (physicalChildAddress p i)).image (List.cons (physicalChildAddress p i))) =
      univ.biUnion (fun i : PhysicalChildIndex q =>
        (F (physicalChildAddress q i)).image (List.cons (physicalChildAddress q i))) := by
    ext a
    constructor
    · intro ha
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp ha
      exact mem_biUnion.mpr ⟨e i,mem_univ _,by rw [childAddressCast_address]; exact hi⟩
    · intro ha
      obtain ⟨j,_,hj⟩ := mem_biUnion.mp ha
      obtain ⟨i,rfl⟩ := e.surjective j
      exact mem_biUnion.mpr ⟨i,mem_univ _,by rwa [childAddressCast_address] at hj⟩
  unfold joinedCodes codeFamilyFrom
  rw [H]

def arbitraryCodeAssembly (p : WholeHalf) (F : ℕ→HalfAddress→TrueAddressCode) : MarkedPath
  | 0 => let w := assembledWarning p (codeFamilyFrom p (F 0))
      (p,if w then {[]} else ∅)
  | n+1 => (p,joinedCodes p (assembledWarning p (codeFamilyFrom p (F 0))) (codeFamilyFrom p (F n)))

theorem arbitraryCodeAssembly_same_counts (p q : WholeHalf)
    (h : ∀ s,(actualArm p s).1=(actualArm q s).1)
    (F : ℕ→HalfAddress→TrueAddressCode) (d : ℕ) :
    (arbitraryCodeAssembly p F d).2=(arbitraryCodeAssembly q F d).2 := by
  have hh : assembledWarning p (codeFamilyFrom p (F 0))=assembledWarning q (codeFamilyFrom q (F 0)) := by
    simp only [assembledWarning,codeFamilyFrom_rootSafe_count p q h]
  cases d
  · simp only [arbitraryCodeAssembly,hh]
  · exact (congrArg (fun b=>joinedCodes p b (codeFamilyFrom p (F _))) hh).trans (codeFamilyFrom_join_count _ _ h _ _)

def dummyBare (n m : ℕ) : WholeHalf :=
  gatherStar (⟨n,fun _=>(phantomWindow,phantomWindow)⟩,⟨m,fun _=>(phantomWindow,phantomWindow)⟩)

set_option maxHeartbeats 1600000 in
theorem arbitraryCodeAssembly_measurable {Ω : Type*} [MeasurableSpace Ω]
    {p : Ω→WholeHalf} (hp : Measurable p) {F : Ω→ℕ→HalfAddress→TrueAddressCode}
    (hF : ∀ d a,Measurable (fun x=>F x d a)) :
    Measurable (fun w=>arbitraryCodeAssembly (p w) (F w)) := by
  apply Measurable.of_eval
  intro d
  let G : Ω×(ℕ×ℕ)→TrueAddressCode :=
    fun x=>(arbitraryCodeAssembly (dummyBare x.2.1 x.2.2) (F x.1) d).2
  have hG : Measurable G := by
    apply measurable_from_prod_countable_left
    intro a
    let q := dummyBare a.1 a.2
    have hQ (t : ℕ) : Measurable (fun x : Ω=>codeFamilyFrom q (F x t)) :=
      Measurable.of_eval (fun j=>hF t (physicalChildAddress q j))
    cases d with
    | zero =>
      exact (measurable_of_countable (fun S : ChildCodeFamily q=>
        if assembledWarning q S then ({[]} : TrueAddressCode) else ∅)).comp (hQ 0)
    | succ d =>
      let C := ChildCodeFamily q
      let f : C×C→TrueAddressCode := fun S=>joinedCodes q (assembledWarning q S.1) S.2
      let g : Ω→C×C := fun x=>(codeFamilyFrom q (F x 0),codeFamilyFrom q (F x d))
      have hf : Measurable f := measurable_of_countable f
      have hg : Measurable g := (hQ 0).prodMk (hQ d)
      change Measurable (f ∘ g)
      exact hf.comp hg
  let ar := fun w=>((actualArm (p w) true).1,(actualArm (p w) false).1)
  have hAr : Measurable ar := ((actualArm_count_measurable true).comp hp).prodMk
    ((actualArm_count_measurable false).comp hp)
  have h : Measurable (fun w=> (p w,G (w,ar w))) :=
    hp.prodMk (hG.comp (measurable_id.prodMk hAr))
  have he : (fun w : Ω=>arbitraryCodeAssembly (p w) (F w) d) =
      fun w=>(p w,G (w,ar w)) := by
    funext w
    apply Prod.ext
    · cases d <;> rfl
    · let q := dummyBare (ar w).1 (ar w).2
      have hc (s : Bool) : (actualArm (p w) s).1=(actualArm q s).1 := by
        cases s <;> rfl
      change (arbitraryCodeAssembly (p w) (F w) d).2=(arbitraryCodeAssembly q (F w) d).2
      exact arbitraryCodeAssembly_same_counts (p w) q hc (F w) d
  rw [he]
  exact h

def graftLiteralChildCode (n : ℕ) (r : MarkedTriple) (d : ℕ) (a : HalfAddress) : TrueAddressCode :=
  if a.1=true ∧ a.2.1=n then (if a.2.2 then (r.2.2 d).2 else (r.2.1 d).2)
  else subAddressCode (!a.1,a.2.1,a.2.2) ((r.1 (d+1)).2)

theorem graftLiteralChildCode_measurable (d : ℕ) (a : HalfAddress) :
    Measurable (fun w : ℕ×MarkedTriple=>graftLiteralChildCode w.1 w.2 d a) := by
  have hS : MeasurableSet {w : ℕ×MarkedTriple | a.1=true ∧ a.2.1=w.1} :=
    (measurable_const.and (measurable_const.eq measurable_fst)).setOf
  apply Measurable.ite hS
  · cases h : a.2.2
    · simp only [Bool.false_eq_true,ite_false]
      exact measurable_snd.comp ((measurable_pi_apply d).comp
        (measurable_fst.comp (measurable_snd.comp measurable_snd)))
    · simp only [ite_true]
      exact measurable_snd.comp ((measurable_pi_apply d).comp
        (measurable_snd.comp (measurable_snd.comp measurable_snd)))
  · exact (measurable_of_countable (subAddressCode (!a.1,a.2.1,a.2.2))).comp
      (measurable_snd.comp ((measurable_pi_apply (d+1)).comp (measurable_fst.comp measurable_snd)))

theorem graftCodeAt_eq (p : WholeStar) (e : WholeClauseHalf) (r : MarkedTriple) (d : ℕ) :
    childCodesAt (gatherStar (appendOpposite p e)) d (mergeOppositeEdgeHistories p e
      (decodeActualChildren (gatherStar p.swap) r.1,r.2)) =
      codeFamilyFrom _ (graftLiteralChildCode p.1.1 r d) := by
  funext c
  obtain ⟨j,rfl⟩ := (appendedIndexEquiv p e).surjective c
  unfold childCodesAt mergeOppositeEdgeHistories codeFamilyFrom
  rw [Equiv.symm_apply_apply]
  cases j with
  | inr b =>
    change finiteWarningRead d (if b then r.2.2 else r.2.1) =
      graftLiteralChildCode p.1.1 r d (true,p.1.1,b)
    cases b <;> simp [graftLiteralChildCode,finiteWarningRead] 
  | inl u =>
    rw [show physicalChildAddress (gatherStar (appendOpposite p e)) ((appendedIndexEquiv p e) (Sum.inl u)) =
      physicalChildAddress (gatherStar p) u from extendKeptChild_address p e u]
    rcases u with ⟨s,j,b⟩
    cases s
    · rfl
    · have hj : j.val < p.1.1 := j.isLt
      simp only [graftLiteralChildCode,physicalChildAddress,true_and,
        ite_eq_right (ne_of_lt hj)]
      rfl

theorem graftSelectedEdge_joint (p : WholeStar) (e : WholeClauseHalf) (r : MarkedTriple) :
    graftSelectedEdge p e r=arbitraryCodeAssembly (gatherStar (appendOpposite p e))
      (fun d=>graftLiteralChildCode p.1.1 r d) := by
  funext d
  cases d with
  | zero => simp only [graftSelectedEdge,assembledHalf,arbitraryCodeAssembly,graftCodeAt_eq]
  | succ d => simp only [graftSelectedEdge,assembledHalf,arbitraryCodeAssembly,graftCodeAt_eq]

theorem graftSelectedEdge_joint_measurable :
    Measurable (fun w : (WholeStar×WholeClauseHalf)×MarkedTriple=>graftSelectedEdge w.1.1 w.1.2 w.2) := by
  rw [show (fun w : (WholeStar×WholeClauseHalf)×MarkedTriple=>graftSelectedEdge w.1.1 w.1.2 w.2)=
      fun w=>arbitraryCodeAssembly (actualAppendBare w.1) (fun d=>graftLiteralChildCode w.1.1.1.1 w.2 d)
    from funext (fun w=>graftSelectedEdge_joint w.1.1 w.1.2 w.2)]
  apply arbitraryCodeAssembly_measurable (actualAppendBare_measurable.comp measurable_fst)
  intro d a
  have hC : Measurable (fun w : (WholeStar×WholeClauseHalf)×MarkedTriple=>w.1.1.1.1) :=
    countedDegreeNat_measurable.comp (measurable_fst.comp (measurable_fst.comp measurable_fst))
  exact (graftLiteralChildCode_measurable d a).comp (hC.prodMk measurable_snd)

#print axioms graftSelectedEdge_joint
#print axioms graftSelectedEdge_joint_measurable
end Response.SATModel.EnergyBridge
