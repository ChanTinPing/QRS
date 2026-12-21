module

public import TrueFourCycleNativeLatePairedLanes
public import TrueFourCycleNativeTwoActiveMismatchChart
@[expose] public section

/-! A real old eager consultation of the shared physical type
through a different logical owner produces a single concrete
first-additional-defect chart. Both actual signed active ancestry
blocks are used; neither the paid word nor the pivotal type is
resampled to create a more convenient support witness. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline PhysicalInvocation InvocationProgram
open scoped List
open Set
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {B n : ℕ}

def fixedDeclaredLanePayments
    (seed : Finset Edge) (ban : Finset Offer) (pivot : EffectiveScopedBase g os B ban)
    (D : ℕ) (c : Call Root g os B) (t : ℝ) (l r : EffectiveScopedBase g os B ban→ℝ)
    (w : List (Address Root g os B)) (sw : Bool) (acts : CatalogTape Root g os B) : Prop :=
  let cat := logicalEffectiveCatalog (Root:=Root) (g:=g) (os:=os) (B:=B) ban
  let kind := logicalMarkerOf (Root:=Root) seed ban
  let L := l∘kind
  let R := r∘kind
  let left := if sw then R else L
  let right := if sw then L else R
  ∀ m∈pivotalPaidSteps nextCall c left right t w,
    Action.invoke m.1 m.2.1∈acts ∧
    kind m.2.1≠pivot ∧ m.2.2.2<m.2.2.1 ∧
    L m.2.1=R m.2.1 ∧ m.2.2.2=L m.2.1 ∧
    ((timed L cat nextCall D (nextCall m.2.1) (L m.2.1)).2=true ∧
     (timed R cat nextCall D (nextCall m.2.1) (R m.2.1)).2=false ∨
     (timed L cat nextCall D (nextCall m.2.1) (L m.2.1)).2=false ∧
     (timed R cat nextCall D (nextCall m.2.1) (R m.2.1)).2=true)

set_option maxHeartbeats 4600000 in
theorem actual_paired_late_lanes_pay_selector_mismatch_by_one_chart
    (hinit : ∀ T∈os,Eligible g T) (seed : Finset Edge) (seen : Finset ℕ)
    (ban offers : Finset Offer) (hAll : within seen g.toFinset=seed)
    (hCanon : ∀ e∈g.toFinset,e.1<e.2) (hN : ∀ e∈g.toFinset,e.2<n)
    (hBan : ∀ T∈os,T∈ban↔faceEdges T⊆seed)
    (hPos : 0<seed.card) (sparsity : ℕ) (hSparse : ∀ U,(within U seed).card≤sparsity*U.card)
    (hInitial : seen.card≤2*seed.card) (D : ℕ) (hD : D≤B) (hB : 0<B)
    (Js : List (MixedJob (Address Root g os B) (Call Root g os B) ℝ))
    (hSeen : ∀ J∈Js,coversFocus seen (physicalCall J.root).focus)
    (hJs : ∀ J∈Js,(physicalCall J.root).focus⊆seed ∧ J.root.history.back=[])
    (roots : Set (Call Root g os B)) (hRoots : ∀ c∈roots,(physicalCall c).focus⊆seed)
    (old localTrace : CatalogTape Root g os B)
    (hOld : old<+:mixedTrace (actualPresentation Root g os B hinit) D Js)
    (hOldClean : extraSnapshot (actualPresentation Root g os B hinit) seed seen old=∅)
    (hCa : Causal nextCall (roots,∅) old) (hSub : localTrace⊆old)
    (M : Finset Edge) (hM : M⊆ordinaryPhysicalSnapshot (actualPresentation Root g os B hinit) seed seen old)
    (r : Call Root g os B) (hr : (physicalCall r).focus⊆seed) (hWord : r.history.back=[] ∧ r.parent=none)
    (hLocal : Causal nextCall ({r},∅) localTrace)
    (hDepth : ∀ c o,Action.invoke c o∈localTrace→c.history.back.length<B)
    (pivot : EffectiveScopedBase g os B ban)
    (a b : Call Root g os B) (ha : a∈roots) (hb : b∈roots) (hPar : a.parent=none)
    (t₀ t₁ : ℝ) (l₀ r₀ l₁ r₁ : EffectiveScopedBase g os B ban→ℝ)
    (hA : declaredScoredLane hinit seed ban pivot D D l₀ r₀ a t₀)
    (hC : declaredScoredLane hinit seed ban pivot D D l₁ r₁ b t₁)
    (c : Call Root g os B) (o : Address Root g os B)
    (hRead : Action.read c o∈localTrace)
    (hSame : o.2=rawMarkerOf ban pivot)
    (hDifferent : logicalMarkerOf seed ban o≠pivot) :
    ∃ (A C : DeclaredMarkerBlock (Root:=Root) (g:=g) (os:=os) (B:=B) hinit seed D)
      (w₀ w₁ : List (Address Root g os B)) (sw₀ sw₁ : Bool) (u₀ v₀ u₁ v₁ : ℝ)
      (boundary : CatalogTape Root g os B) (j₀ j₁ j₂ : ℕ)
      (code : CappedShapeCode n seed.card j₀ j₁ j₂ ((2*sparsity+15)*1+M.card))
      (F : LabelledPlane PhysicalShapeNode) (marks X : Finset Edge),
      let k := logicalMarkerOf (Root:=Root) seed ban
      A.start=a ∧ C.start=b ∧ k A.pivot=pivot ∧ k C.pivot=pivot ∧
      A.actions=pivotalActions nextCall a w₀ ∧ C.actions=pivotalActions nextCall b w₁ ∧
      pivotalLast nextCall a ((if sw₀ then r₀ else l₀)∘k) ((if sw₀ then l₀ else r₀)∘k)
        t₀ w₀=some (A.last,A.pivot,u₀,v₀) ∧
      pivotalLast nextCall b ((if sw₁ then r₁ else l₁)∘k) ((if sw₁ then l₁ else r₁)∘k)
        t₁ w₁=some (C.last,C.pivot,u₁,v₁) ∧
      fixedDeclaredLanePayments seed ban pivot D a t₀ l₀ r₀ w₀ sw₀ A.actions ∧
      fixedDeclaredLanePayments seed ban pivot D b t₁ l₁ r₁ w₁ sw₁ C.actions ∧
      v₀<u₀ ∧ v₁<u₁ ∧ boundary<+:old++A.actions++C.actions ∧ old<+:boundary ∧
      j₁=0 ∧ j₂=1 ∧ j₀≤((2*sparsity+15)*1+M.card)*(D+1) ∧ M⊆marks ∧
      marks.card≤(2*sparsity+15)*1+M.card ∧ decodeCappedShape seed seen code=some (F,marks,X) ∧
      X.card=seed.card+1+2*(j₀+1) ∧ X⊆g.toFinset := by
  classical
  obtain ⟨A,w₀,u₀,v₀,sw₀,hAR,hAT,hAP,hAK,hAM,ht₀,hPA⟩ := hA
  obtain ⟨C,w₁,u₁,v₁,sw₁,hCR,hCT,hCP,hCK,_,ht₁,hPC⟩ := hC
  obtain ⟨boundary,j₀,j₁,j₂,code,F,marks,X,hEnd,hBegin,h0,h1,hBudget,hKeep,hMarks,hDecode,hCard,hX⟩ :=
    actual_two_active_selector_mismatch_concrete_chart hinit seed seen ban offers hAll hCanon hN
      hBan hPos sparsity hSparse hInitial D hD hB Js hSeen hJs roots hRoots old localTrace hOld
      hOldClean hCa hSub M hM A C (hAR.symm ▸ ha) (hCR.symm ▸ hb) (hAR.symm ▸ hPar)
      r hr hWord hLocal hDepth c o hRead (hSame.trans hAM.symm) (hAK.symm ▸ hDifferent)
  have hA' : pivotalLast nextCall a ((if sw₀ then r₀ else l₀)∘logicalMarkerOf seed ban)
      ((if sw₀ then l₀ else r₀)∘logicalMarkerOf seed ban) t₀ w₀=some (A.last,A.pivot,u₀,v₀) := by
    cases sw₀ <;> exact hAP
  have hC' : pivotalLast nextCall b ((if sw₁ then r₁ else l₁)∘logicalMarkerOf seed ban)
      ((if sw₁ then l₁ else r₁)∘logicalMarkerOf seed ban) t₁ w₁=some (C.last,C.pivot,u₁,v₁) := by
    cases sw₁ <;> exact hCP
  exact ⟨A,C,w₀,w₁,sw₀,sw₁,u₀,v₀,u₁,v₁,boundary,j₀,j₁,j₂,code,F,marks,X,
    hAR,hCR,hAK,hCK,hAT,hCT,hA',hC',hPA,hPC,ht₀,ht₁,hEnd,hBegin,h0,h1,hBudget,
    hKeep,hMarks,hDecode,hCard,hX⟩

end
end JSP960.TrueFourCycle
