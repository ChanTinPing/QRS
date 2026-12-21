module

public import TrueFourCycleNativePairedMarkerBlocks
@[expose] public section

/-! An active effective flip at a prescribed logical coordinate
carries the very same priced path and declared chart. No existential
replacement of a clock-priced path by an unrelated support route. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Visits
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open scoped List
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {B : ℕ}

set_option maxHeartbeats 3400000 in
theorem effective_flip_has_priced_declared_marker
    (hinit : ∀ T∈os,Eligible g T) (seed : Finset Edge) (ban : Finset Offer)
    (pivot : EffectiveScopedBase g os B ban) (depth fuel : ℕ) (hf : depth≤fuel)
    (l r : EffectiveScopedBase g os B ban→ℝ)
    (hAgree : ∀ a,a≠pivot→l a=r a)
    (t : ℝ) (c : Call Root g os B)
    (hFocus : (physicalCall c).focus⊆seed) (hStart : c.history.back=[]) :
    let cat := logicalEffectiveCatalog (Root:=Root) (g:=g) (os:=os) (B:=B) ban
    let kind := logicalMarkerOf (Root:=Root) seed ban
    let L := l∘kind
    let R := r∘kind
    ¬RawReach L cat nextCall depth c t →
    ¬RawReach R cat nextCall depth c t →
    (timed L cat nextCall depth c t).2 ≠ (timed R cat nextCall depth c t).2 →
    ∃ (M : DeclaredMarkerBlock (Root:=Root) (g:=g) (os:=os) (B:=B) hinit seed depth)
      (s : List (Address Root g os B)) (u v : ℝ) (swap : Bool),
      let left := if swap then R else L
      let right := if swap then L else R
      M.start=c ∧ M.actions=pivotalActions nextCall c s ∧
      pivotalLast nextCall c left right t s=some (M.last,M.pivot,u,v) ∧
      kind M.pivot=pivot ∧ M.pivot.2=rawMarkerOf ban pivot ∧ v<u ∧
      (∀ m∈pivotalPaidSteps nextCall c left right t s,
        Action.invoke m.1 m.2.1∈M.actions ∧
        kind m.2.1≠pivot ∧ m.2.2.2<m.2.2.1 ∧
        L m.2.1=R m.2.1 ∧ m.2.2.2=L m.2.1 ∧
        ((timed L cat nextCall fuel (nextCall m.2.1) (L m.2.1)).2=true ∧
         (timed R cat nextCall fuel (nextCall m.2.1) (R m.2.1)).2=false ∨
         (timed L cat nextCall fuel (nextCall m.2.1) (L m.2.1)).2=false ∧
         (timed R cat nextCall fuel (nextCall m.2.1) (R m.2.1)).2=true)) := by
  intro cat kind L R hLeft hRight hFlip
  let P := actualPresentation Root g os B hinit
  have hCut : ∀ c,cat c⊆P.catalog c := logical_effective_catalog_subset_raw ban
  have hAL (o : Address Root g os B) (h : kind o≠pivot) : L o=R o := hAgree _ h
  have hG {left right : Address Root g os B→ℝ}
      (hAg : ∀ o,kind o≠pivot→left o=right o)
      (hl : (timed left cat nextCall depth c t).2=true)
      (hr : (timed right cat nextCall depth c t).2=false) :
      ∃ s,PairedPivotPath (cat∘nextCall) kind pivot depth left right t (cat c) s := by
    rw [congrArg Prod.snd (timed_forget left cat nextCall depth c t)] at hl
    rw [congrArg Prod.snd (timed_forget right cat nextCall depth c t)] at hr
    exact paired_pivot_path_of_signed_difference (cat∘nextCall) kind pivot depth left right hAg t (cat c)
      hl hr
  cases hl:(timed L cat nextCall depth c t).2 <;> cases hr:(timed R cat nextCall depth c t).2
  · exact (hFlip (hl.trans hr.symm)).elim
  · obtain ⟨s,hs⟩ := hG (fun o h=>(hAL o h).symm) hr hl
    obtain ⟨d,a,u,v,hLast,hk,ht,hAnc,hLen,hPaid⟩ := paired_pivotal_trace_has_actual_prices P cat hCut
      kind pivot depth fuel hf R L t c s hRight hLeft hs
    let M : DeclaredMarkerBlock (Root:=Root) hinit seed depth :=
      ⟨c,d,a,pivotalActions nextCall c s,hAnc,hFocus,hStart,by change (pivotalActions P.next c s).length/2≤_; omega⟩
    refine ⟨M,s,u,v,true,rfl,rfl,hLast,hk,?_,ht,?_⟩
    · change a.2=rawMarkerOf ban pivot
      rw [←hk,show rawMarkerOf ban (kind a)=a.2 from rawMarkerOf_logicalMarkerOf seed ban a]
    · intro m hm
      have h := hPaid m hm
      exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1.symm,h.2.2.2.2.1.trans h.2.2.2.1,
        h.2.2.2.2.2.elim (fun h=>.inr ⟨h.2,h.1⟩) (fun h=>.inl ⟨h.2,h.1⟩)⟩
  · obtain ⟨s,hs⟩ := hG hAL hl hr
    obtain ⟨d,a,u,v,hLast,hk,ht,hAnc,hLen,hPaid⟩ := paired_pivotal_trace_has_actual_prices P cat hCut
      kind pivot depth fuel hf L R t c s hLeft hRight hs
    let M : DeclaredMarkerBlock (Root:=Root) hinit seed depth :=
      ⟨c,d,a,pivotalActions nextCall c s,hAnc,hFocus,hStart,by change (pivotalActions P.next c s).length/2≤_; omega⟩
    refine ⟨M,s,u,v,false,rfl,rfl,hLast,hk,?_,ht,hPaid⟩
    change a.2=rawMarkerOf ban pivot
    rw [←hk,show rawMarkerOf ban (kind a)=a.2 from rawMarkerOf_logicalMarkerOf seed ban a]
  · exact (hFlip (hl.trans hr.symm)).elim

end
end JSP960.TrueFourCycle

