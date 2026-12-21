module

public import CriticalQueryTrueResidualSimplePathsFirstExtraToChart
public import CriticalQueryTrueResidualSimplePathsShortCountKeys
@[expose] public section
namespace JSP960.TerminalDegreeAdaptive.ManySpines
open Finset TerminalInvariants RemovalProcess RemovalTerminalLaw BookJointSurvival BookPrivateCavity.SameM
open BookSingleSurvival Catalog Visits Chronological CanonicalDefect SeedOrigin
open SeedAndAncestors ScaffoldClosure PathLayout ActualSpines EncodedBudget LayoutCharge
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
theorem p3_actual_first_extra_early_chart
    (hi : ∀ T∈os,Eligible g T) (rootFocus : Root→Finset (HostEdge g)) (t : ℝ)
    (hPlan : ∀ p∈plan,p.1=rootCall p.1.root (rootFocus p.1.root) ∧ p.2=t)
    (hFuel : fuel≤L+1) (d : ℕ) (hCutSize : 2*d+4≤K)
    (hN : (trialsTrace plan fuel get).Nodup)
    (row : Call Root g os L × ℝ) (hrow : row∈plan)
    (roots : Call Root g os L→Prop)
    (pre post : List (Event (Op Root g os L))) (q : Op Root g os L)
    (hSplit : trialsTrace plan fuel get=pre.map CanonicalDefect.erase ++ .enter q.1 :: post.map CanonicalDefect.erase)
    (G : ExtraAt (spec hi roots) pre.reverse q)
    (hEarly : ∀ o : Address Root g os L,.enter o∈pre.map CanonicalDefect.erase ++ [.enter q.1] →
      o.1.history.back.length+1<d)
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
    ∃ (P Q : TrialSpine plan fuel get) (ts : List (ℕ×ℕ×ℕ)),
      ts.length≤P.path.length+Q.path.length ∧
      let m := ts.length
      ∃ (A B : Fin m→Fin (m+4)) (f : Fin (m+4)→Fin n) (a : Fin (m+4)×Fin (m+4)),
        let E := insert a (pathRoleEdges m A B)
        f∈degreePositiveChartEmbeddings (pathRoleRootSet m) (pathRootPins z x) E g ∧
        (∀ j,(f (pathRoleChild m j)).val=(ts.get j).1 ∧
          (f (A j)).val=(ts.get j).2.1 ∧ (f (B j)).val=(ts.get j).2.2) ∧
        degreeEdgeLabels f a={G.z,G.y} ∧
        t4RootedTemplateCount (pathRoleRootSet m) (pathRootPins z x) E g <
          (n:ℝ)^σ*((n:ℝ)^2*(t4CutP n)^3)*D^m*t4CutP n := by
  let U : Finset ℕ := {z.val,x.val,u.val,v.val}
  let A : Finset ℕ := {z.val,x.val}
  have hSub : A⊆U := by
    intro w hw
    simp only [A,U,mem_insert,mem_singleton] at hw ⊢
    tauto
  obtain ⟨P,Q,born,hP,hPre,hZ,hI,hBorn,hY,hFree,hOwn⟩:=
    short_actual_roster_owned hi roots row hrow pre post q hSplit hN G seed U hO hInitial
  obtain ⟨ts,hDag,hLen,hPos,hLabels',hFace⟩:=
    p3_selected_spines_actual_chart hi rootFocus plan t hPlan hFuel hN U A hSub
      hReg hInside hAvoid P Q born hI hFree hBorn
  obtain ⟨hExtra,hZY,hNo⟩:=p3_extra_not_in_selected_faces hi roots pre.reverse q G _ born hOwn
  have hSize (W : TrialSpine plan fuel get) (hW : ∀ a∈W.addresses,a∈addresses P Q) :
      W.path.length<d := by
    have h0 := hEarly q.1 (List.mem_append_right _ List.mem_cons_self)
    by_cases hEmpty : W.path=[]
    · simp [hEmpty]; omega
    · have hNE : W.addresses≠[] := by
        intro he
        have hC := congrArg List.length he
        simp only [TrialSpine.addresses,ancestry_length,List.length_nil,List.length_eq_zero_iff] at hC
        exact hEmpty hC
      cases hLast : W.addresses.getLast? with
      | none => exact (hNE (List.getLast?_eq_none_iff.mp hLast)).elim
      | some o =>
        have hMem := hW _ (ActualSpines.last_mem hLast)
        have hFr : .enter o∈pre.map CanonicalDefect.erase++[.enter q.1] := by
          by_cases he : o=q.1
          · simp [he]
          · exact List.mem_append_left _ (hPre o hMem he)
        have hR : W.start=rootCall W.start.root (rootFocus W.start.root) :=
          (hPlan (W.start,W.limit) W.origin).1
        have hC := root_path_length_of_last W.start.root (rootFocus W.start.root) W.path
          (W.lengthBound.trans hFuel) o (by rw [←hR]; exact hLast)
        exact hC ▸ hEarly o hFr
  have hM : ts.length+4≤K := by
    have h1 := hSize P (fun _ ha=>List.mem_append_left _ ha)
    have h2 := hSize Q (fun _ ha=>List.mem_append_right _ ha)
    omega
  have hzAddr : q.1∈addresses P Q := List.mem_append_left _ (ActualSpines.last_mem hP)
  have hz : G.z∈ts.map Prod.fst := (hLabels' _).mpr ⟨q.1,hzAddr,hZ⟩
  have hOld : G.y∈[z.val,x.val,u.val,v.val]++ts.map Prod.fst := by
    rcases mem_union.mp hY with h|h
    · exact List.mem_append_left _ (by simpa [U] using h)
    · obtain ⟨o,ho,he⟩:=mem_image.mp h
      exact List.mem_append_right _ ((hLabels' _).mpr ⟨o,List.mem_toFinset.mp ho,he⟩)
  have hOut : G.z∉U := hZ ▸ hFree q.1 hzAddr
  have hB (i : ℕ) (hi' : i∈[z.val,x.val,u.val,v.val]++ts.map Prod.fst) : i<n := by
    rcases List.mem_append.mp hi' with h|h
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl|rfl|rfl <;> exact Fin.isLt _
    · obtain ⟨a,ha,he⟩:=(hLabels' i).mp h
      exact he ▸ hRange a.2.1 (List.mem_toFinset.mp a.2.2) _ (born_label_mem (hBorn a ha))
  have hNo' (w : ℕ×ℕ×ℕ) (hw : w∈ts) :
      ¬(G.z∈({w.1,w.2.1,w.2.2}:Finset ℕ)∧G.y∈({w.1,w.2.1,w.2.2}:Finset ℕ)) := by
    obtain ⟨o,ho,he⟩:=hFace w hw
    exact he ▸ hNo o (List.mem_toFinset.mpr ho)
  exact ⟨P,Q,ts,hLen,path_short_first_extra_cut_chart hCut hn hp hp1 hD hD1 z x _ _
    hLabels hSeeds ts hM hDag (fun t ht=>⟨(hPos t ht).1,(hPos t ht).2.1⟩) (fun t ht=>(hPos t ht).2.2)
    hB G.z G.y hZY hz hOld hOut hExtra hNo'⟩

end
end JSP960.TerminalDegreeAdaptive.ManySpines

