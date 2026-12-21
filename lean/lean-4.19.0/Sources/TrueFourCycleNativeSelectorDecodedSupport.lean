module

public import TrueFourCycleNativeAppendedMarkerBlocks
public import TrueFourCyclePreplantedDiagnosticSpread
@[expose] public section

/-! A real selector disagreement paired with a genuinely active
effective pivot now decodes a physical first-extra support of
polynomial size. Appending the latter's declared ancestry is a
geometry operation only. The same deterministic decoded support
can be paid by one stopped accepted-prefix spread estimate. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open scoped List
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {B n : ℕ}

set_option maxHeartbeats 3400000 in
theorem actual_active_selector_extra_gives_bounded_spread_code
    (hinit : ∀ T∈os,Eligible g T)
    (seed : Finset Edge) (seen : Finset ℕ) (ban offers : Finset Offer)
    (hAll : within seen g.toFinset=seed) (hCanon : ∀ e∈g.toFinset,e.1<e.2)
    (hN : ∀ e∈g.toFinset,e.2<n)
    (hBan : ∀ T∈os,T∈ban↔faceEdges T⊆seed)
    (hPos : 0<seed.card) (a : ℕ) (hSparse : ∀ U,(within U seed).card≤a*U.card)
    (hInitial : seen.card≤2*seed.card)
    (D : ℕ) (hD : D≤B)
    (Js : List (MixedJob (Address Root g os B) (Call Root g os B) ℝ))
    (hSeen : ∀ J∈Js,coversFocus seen (physicalCall J.root).focus)
    (hJs : ∀ J∈Js,(physicalCall J.root).focus⊆seed ∧ J.root.history.back=[])
    (old localOld : List (Action (Call Root g os B) (Address Root g os B)))
    (roots : Set (Call Root g os B))
    (hOld : old<+:mixedTrace (actualPresentation Root g os B hinit) D Js)
    (hCa : Causal nextCall (roots,∅) old)
    (hRoots : ∀ c∈roots,(physicalCall c).focus⊆seed)
    (hSub : localOld⊆old)
    (r₁ r₂ : Call Root g os B) (h₁ : (physicalCall r₁).focus⊆seed) (h₂ : r₂∈roots)
    (hw₁ : r₁.history.back=[] ∧ r₁.parent=none)
    (hw₂ : r₂.history.back=[] ∧ r₂.parent=none)
    (hLocal : Causal nextCall ({r₁},∅) localOld)
    (hB : 0<B)
    (hDepth : ∀ c o,Action.invoke c o∈localOld→c.history.back.length<B)
    {c : Call Root g os B} {o : Address Root g os B}
    (ho : Action.read c o∈localOld)
    (target : EffectiveScopedBase g os B ban) (fuel : ℕ) (hCap : fuel+r₂.history.back.length≤B)
    (l r : EffectiveScopedBase g os B ban→ℝ)
    (hAgree : ∀ a,a≠target→l a=r a) (t : ℝ)
    (hFlip : (timed (l∘logicalMarkerOf seed ban) (logicalEffectiveCatalog ban) nextCall fuel r₂ t).2≠
      (timed (r∘logicalMarkerOf seed ban) (logicalEffectiveCatalog ban) nextCall fuel r₂ t).2)
    (hRaw : o.2=rawMarkerOf ban target)
    (hDistinct : logicalMarkerOf seed ban o≠target) :
    ∃ (b j k : ℕ) (code : CappedShapeCode n seed.card b j k ((2*a+15)*1))
      (F : LabelledPlane PhysicalShapeNode) (marks X : Finset Edge),
      j=0 ∧ k=1 ∧ b≤(2*a+15)*(max D fuel+1) ∧ marks.card≤2*a+15 ∧
      decodeCappedShape seed seen code=some (F,marks,X) ∧
      X.card=seed.card+1+2*(b+1) ∧ X⊆g.toFinset := by
  classical
  let P := actualPresentation Root g os B hinit
  have hPre : Chronology P seen old := by
    obtain ⟨tail,hTail⟩ := hOld
    exact (hTail.symm ▸ mixedTrace_chronology P D Js seen hSeen).prefix P
  obtain ⟨d,p,mark,hPath,_,hLen,hExtra⟩ :=
    actual_selector_disagreement_and_active_effective_flip_pay_joint_extra hinit hPre hCa hSub
      hCanon hAll hRoots ban hBan r₁ r₂ h₁ h₂ hw₁ hw₂ hLocal hB hDepth ho target fuel hCap
      l r hAgree t hFlip hRaw hDistinct
  have hR₂ : coversFocus seen (P.data r₂).focus := by
    intro e he
    have hE : e∈within seen g.toFinset := hAll.symm ▸ hRoots r₂ h₂ he
    exact (Finset.mem_filter.mp hE).2
  have hC : Chronology P seen (old++mark) := hPre.append P
    (hPath.gives_chronology _ (hR₂.mono (advance_extends P _ _)))
  have hM : r₂∈(memory P.next (roots,∅) old).1 := (memory_extends P.next (roots,∅) old).1 h₂
  have hAllCa : Causal nextCall (roots,∅) (old++mark) := hCa.append (hPath.gives_causal _ hM)
  have hBlocks := actual_appended_marker_prefix_blocks_and_depth hinit seed seen D Js hSeen hJs
    old hOld mark hPath ⟨hRoots r₂ h₂,hw₂.1⟩
  have hFuel : mark.length/2≤fuel := by omega
  have hMax : max D (mark.length/2)≤max D fuel := max_le_max (le_refl _) hFuel
  have hCap' : max D fuel≤B := max_le hD (by omega)
  have hBound (c' : Call Root g os B) (o' : Address Root g os B)
      (hMem : Action.invoke c' o'∈old++mark) : c'.history.back.length<max D fuel :=
    ((hBlocks _ ⟨[],by simp⟩ c' o' hMem).2).trans_le hMax
  exact actual_bounded_clean_first_extra_chart hinit seed seen ban offers hAll (old++mark) roots hC hAllCa
    hCanon hN hRoots hBan hPos a hSparse hInitial (max D fuel) hBound
    (fun c o h=> (hBound c o h).trans_le hCap')
    (fun p hp c o h=>(hBlocks p hp c o h).1) hExtra

end
end JSP960.TrueFourCycle

