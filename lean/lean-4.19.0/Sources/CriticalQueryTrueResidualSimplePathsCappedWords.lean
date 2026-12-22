module

public import CriticalQueryTrueResidualSimplePathsFirstExtraLayout
public import CriticalQueryTrueResidualSimplePathsAbortCover
public import CriticalQueryTrueResidualSimplePathsShortWord
public import CriticalQueryTrueResidualSimplePathsShortCountKeys
@[expose] public section
namespace JSP960.TerminalDegreeAdaptive.ManySpines
open Finset TerminalInvariants RemovalProcess RemovalTerminalLaw BookJointSurvival BookPrivateCavity.SameM
open BookSingleSurvival Catalog Visits Chronological CanonicalDefect SeedOrigin
open SeedAndAncestors ScaffoldClosure PathLayout ActualSpines EncodedBudget LongBin PriorCompetition DefectPaths
open scoped Classical List
noncomputable section
universe u
variable {K n : ℕ} {σ D : ℝ}
variable {Root : Type u} {g : Graph} {os : List Offer} {L : ℕ}
local instance : DecidableEq Offer := Classical.decEq _
local instance : DecidableEq (Address Root g os L) := Classical.decEq _
variable {plan : List (Call Root g os L × ℝ)} {fuel : ℕ} {get : Address Root g os L→ℝ}

/-- Direct conversion of a true first-extra event on the anchored
P3 seed to one positive rooted witness chart. No shape hypothesis
at the level of host graph embeddings is left in this conversion. -/
theorem p3_actual_first_extra_layout_capped_words
    (hi : ∀ T∈os,Eligible g T) (rootFocus : Root→Finset (HostEdge g)) (t : ℝ)
    (hPlan : ∀ p∈plan,p.1=rootCall p.1.root (rootFocus p.1.root) ∧ p.2=t)
    (hFuel : fuel≤L+1) (s₀ : ℕ) (hCutSize : 3*s₀+2≤K) (hKS : s₀+4≤K)
    (hSmall : D^s₀*t4CutP n≤1)
    (J : ℕ) (hDepth : (trialsTrace plan fuel get).countP degreeEntryBit≤J)
    (hN : (trialsTrace plan fuel get).Nodup)
    (row : Call Root g os L × ℝ) (hrow : row∈plan)
    (roots : Call Root g os L→Prop)
    (pre post : List (Event (Op Root g os L))) (q : Op Root g os L)
    (hSplit : trialsTrace plan fuel get=pre.map CanonicalDefect.erase ++ .enter q.1 :: post.map CanonicalDefect.erase)
    (G : ExtraAt (spec hi roots) pre.reverse q)
    (z x u v : Fin n) (seed : Finset Edge)
    (hO : Origin seed ({z.val,x.val,u.val,v.val}:Finset ℕ) G.before.state)
    (hInitial : ∀ w∈({z.val,x.val,u.val,v.val}:Finset ℕ),
      w∈G.before.state.known ∧ G.before.state.data.rank w=0)
    (hReg : ∀ row∈plan,Regular (physicalCall row.1))
    (hInside : ∀ row∈plan,focusInside row.1 ({z.val,x.val,u.val,v.val}:Finset ℕ))
    (hAvoid : ∀ row∈plan,∀ e∈(physicalCall row.1).focus,
      ¬(e.1∈({z.val,x.val}:Finset ℕ) ∧ e.2∈({z.val,x.val}:Finset ℕ)))
    (hSeeds : edge z.val u.val∈g.toFinset ∧ edge u.val v.val∈g.toFinset ∧ edge x.val v.val∈g.toFinset)
    (hLabels : ([z.val,x.val,u.val,v.val] : List ℕ).Nodup)
    (hRange : ∀ T∈os,∀ y∈faceVerts T,y<n)
    (hCut : ¬t4RootedBoundedSizeBad K σ n g)
    (hn : 0<(n:ℝ)) (hp : 0<t4CutP n) (hp1 : t4CutP n≤1)
    (hD : D=(n:ℝ)*(t4CutP n)^2) (hD1 : 1≤D) :
    ∃ X : Layout Root os L,
      pathConditions get fuel (rootCall X.r (rootFocus X.r)) t (X.stem++X.left) ∧
      pathConditions get fuel (rootCall X.s (rootFocus X.s)) t (X.stem++X.right) ∧
      (X.stem++X.left).length≤J ∧ (X.stem++X.right).length≤J ∧
      let w := p3LayoutWords X
      let s := X.stem.length+X.left.length+X.right.length
      let d := s-s₀
      let e := degreeForkClip d w
      let c := rootCall (L:=L) (os:=os) X.r (rootFocus X.r)
      let r := rootCall (L:=L) (os:=os) X.s (rootFocus X.s)
      if s<s₀ then
        P3ShortWordChart g s σ D z x u.val v.val ((degreeForkConcat w).map Subtype.val)
      else P3LateWordChart g s₀ σ z ({z.val,x.val,u.val,v.val}∪
          p3WordVertices ((degreeForkConcat e).map Subtype.val))
          (p3TwoClippedFoci c r e) (((degreeForkConcat w).drop d).map Subtype.val) := by
  let U : Finset ℕ := {z.val,x.val,u.val,v.val}
  let A : Finset ℕ := {z.val,x.val}
  have hSub : A⊆U := by
    intro w hw
    simp only [A,U,mem_insert,mem_singleton] at hw ⊢
    tauto
  obtain ⟨P,Q,born,hP,_,hZ,hI,hBorn,hY,hFree,hOwn,hMark⟩:=
    short_actual_roster_endpoints hi roots row hrow pre post q hSplit hN G seed U hO hInitial
  obtain ⟨ts,hDag,_,hPos,hLabels',hFace,hSync,X,hR,hS,hLw,hRw,hWord,hLen,hFoci⟩:=
    p3_selected_spines_layout_chart hi rootFocus plan t hPlan hFuel hN U A hSub
      hReg hInside hAvoid P Q born hI hFree hBorn
  obtain ⟨c,hTc⟩:=hPlan (P.start,P.limit) P.origin
  obtain ⟨r,hTr⟩:=hPlan (Q.start,Q.limit) Q.origin
  dsimp only at c hTc r hTr
  have hLP : pathConditions get fuel (rootCall X.r (rootFocus X.r)) t (X.stem++X.left) := by
    rw [hR,hLw,←c,←hTc]
    exact P.conditions
  have hRP : pathConditions get fuel (rootCall X.s (rootFocus X.s)) t (X.stem++X.right) := by
    rw [hS,hRw,←r,←hTr]
    exact Q.conditions
  have hDepth' (P : TrialSpine plan fuel get) : P.path.length≤J := by
    have hh := (List.Sublist.countP_le (p:=degreeEntryBit) P.ordered).trans hDepth
    rw [ancestry_append_entry,List.countP_map] at hh
    rw [show degreeEntryBit ∘ Event.enter = (fun _ : Address Root g os L=>true) from rfl,
      List.countP_true,ancestry_length] at hh
    exact hh
  refine ⟨X,hLP,hRP,hLw.symm ▸ hDepth' P,hRw.symm ▸ hDepth' Q,?_⟩
  dsimp only
  let w := p3LayoutWords X
  let s := X.stem.length+X.left.length+X.right.length
  let d := s-s₀
  let e := degreeForkClip d w
  let c' := rootCall (L:=L) (os:=os) X.r (rootFocus X.r)
  let r' := rootCall (L:=L) (os:=os) X.s (rootFocus X.s)
  let words := (degreeForkConcat w).map Subtype.val
  have hWords : words.map faceVerts=ts.map (fun p=>{p.1,p.2.1,p.2.2}) := by
    unfold words degreeForkConcat w p3LayoutWords
    rw [List.map_map]
    exact hWord
  have hD' : ts.length=s := hLen
  obtain ⟨hExtra,hZY,hNo⟩:=p3_extra_not_in_selected_faces hi roots pre.reverse q G _ born hOwn
  have hzAddr : q.1∈addresses P Q := List.mem_append_left _ (ActualSpines.last_mem hP)
  have hz : G.z∈ts.map Prod.fst := (hLabels' _).mpr ⟨q.1,hzAddr,hZ⟩
  have hOld : G.y∈U ∨ G.y∈ts.map Prod.fst := by
    rcases mem_union.mp hY with h|h
    · exact Or.inl h
    · obtain ⟨o,ho,he⟩:=mem_image.mp h
      exact Or.inr ((hLabels' _).mpr ⟨o,List.mem_toFinset.mp ho,he⟩)
  have hB (i : ℕ) (hm : i∈U∪(ts.map Prod.fst).toFinset) : i<n := by
    rcases mem_union.mp hm with h|h
    · simp only [U,mem_insert,mem_singleton] at h
      rcases h with rfl|rfl|rfl|rfl <;> exact Fin.isLt _
    · obtain ⟨a,ha,he⟩:=(hLabels' i).mp (List.mem_toFinset.mp h)
      exact he ▸ hRange a.2.1 (List.mem_toFinset.mp a.2.2) _ (born_label_mem (hBorn a ha))
  have hNo' (p : ℕ×ℕ×ℕ) (hw : p∈ts) :
      ¬(G.z∈({p.1,p.2.1,p.2.2}:Finset ℕ)∧G.y∈({p.1,p.2.1,p.2.2}:Finset ℕ)) := by
    obtain ⟨o,ho,he⟩:=hFace p hw
    exact he ▸ hNo o (List.mem_toFinset.mpr ho)
  change if s<s₀ then P3ShortWordChart g s σ D z x u.val v.val words else
    P3LateWordChart g s₀ σ z (U∪p3WordVertices ((degreeForkConcat e).map Subtype.val))
      (p3TwoClippedFoci c' r' e) (((degreeForkConcat w).drop d).map Subtype.val)
  by_cases hShort : s<s₀
  · rw [ite_eq_left hShort,←hD']
    have hB' (i : ℕ) (hi : i∈[z.val,x.val,u.val,v.val]++ts.map Prod.fst) : i<n := by
      apply hB i
      rcases List.mem_append.mp hi with he|he
      · exact mem_union_left _ (by simpa [U] using he)
      · exact mem_union_right _ (List.mem_toFinset.mpr he)
    have hy' : G.y∈[z.val,x.val,u.val,v.val]++ts.map Prod.fst :=
      List.mem_append.mpr (hOld.imp (by simp [U]) id)
    exact p3_short_physical_word_chart hCut hn hp hp1 hD hD1 z x u.val v.val hLabels hSeeds
      ts (by omega) hDag (fun t ht=>⟨(hPos t ht).1,(hPos t ht).2.1⟩) (fun t ht=>(hPos t ht).2.2)
      hB' G.z G.y hZY hz hy' (hZ ▸ hFree q.1 hzAddr) hExtra hNo' words hWords
  · rw [ite_eq_right hShort]
    have hRoutesL := actual_route _ _ _ _ _ hLP
    have hRoutesR := actual_route _ _ _ _ _ hRP
    have hLL := (degree_append_route_iff c' X.stem X.left).mp (by simpa only [List.length_append] using hRoutesL)
    have hRR := (degree_append_route_iff r' X.stem X.right).mp (by simpa only [List.length_append] using hRoutesR)
    obtain ⟨hClipWord,hClipFocus⟩:=p3_layout_clip_tapes c' r' w hLL.1 hLL.2 hRR.2 d
    have hsz : s₀≤ts.length := by omega
    have hd : ts.length-s₀=d := by simp [d,hD']
    have hc' : c'=P.start := by dsimp only [c']; rw [hR,←c]
    have hr' : r'=Q.start := by dsimp only [r']; rw [hS,←r]
    have hCov := hFoci d G.z G.y
    dsimp only at hCov
    have hCov' : p3SmallBoundary (ts.drop d) G.z G.y⊆p3TwoClippedFoci c' r' e∪{G.z,G.y} := by
      rw [show p3TwoClippedFoci c' r' e =
        degreeFocusVertices (follow P.start (P.path.take d))∪
          degreeFocusVertices (follow Q.start (Q.path.take (min d X.stem.length+(d-P.path.length)))) by
            rw [hClipFocus,hc',hr']; simp [w,p3LayoutWords,hLw,hRw]]
      exact hCov.1
    obtain ⟨_,hPre,P',f,a,hB',_,hf,hTape,hCount⟩:=
      p3_late_selected_count hCut hn hp hp1 hD hD1 hSmall hCutSize z U ts hDag
        hsz hB (fun v hv=>⟨(hPos v hv).1,(hPos v hv).2.1⟩) G.z G.y
        (Or.inr hz) hOld hZY hExtra hNo' hi P Q (hReg _ P.origin) (hReg _ Q.origin) hN born
        (fun _ ha _ hb=>hI (List.mem_toFinset.mpr ha) (List.mem_toFinset.mpr hb)) hBorn
        (fun y=>(hLabels' y).mp) hSync q.1 hP hZ (hMark.imp And.right id)
    rw [hd] at hPre
    obtain ⟨hMem,hV⟩:=p3_old_boundary_inventory U words ts d G.z G.y _ hWords hPre hCov'
    have hV' : words.take d=(degreeForkConcat e).map Subtype.val := by
      rw [←List.map_take,hClipWord]
    rw [hV'] at hMem hV
    refine ⟨p3SmallBoundary (ts.drop (ts.length-s₀)) G.z G.y,
      by simpa only [hd] using hMem,by simpa only [hd] using hV,
      by simpa only [hd] using hCov.2,hB',P',f,a,hf,?_,hCount⟩
    have hT := congrArg (List.drop d) hWords
    simp only [←List.map_drop] at hT
    rw [List.map_drop]
    change ((words.drop d).map faceVerts)=_
    exact hT.trans (by simpa only [hd] using hTape)

end
end JSP960.TerminalDegreeAdaptive.ManySpines
#print axioms JSP960.TerminalDegreeAdaptive.ManySpines.p3_actual_first_extra_layout_capped_words
