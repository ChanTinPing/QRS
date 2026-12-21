module

public import CriticalQueryTrueResidualSimplePathsLateSelected
public import CriticalQueryTrueResidualSimplePathsShortCountKeys
@[expose] public section
namespace JSP960.TerminalDegreeAdaptive.ManySpines
open Finset TerminalInvariants RemovalProcess RemovalTerminalLaw BookJointSurvival BookPrivateCavity.SameM
open BookSingleSurvival Catalog Visits Chronological CanonicalDefect SeedOrigin
open SeedAndAncestors ScaffoldClosure PathLayout ActualSpines EncodedBudget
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
theorem p3_actual_first_extra_late_dichotomy
    (hi : ∀ T∈os,Eligible g T) (rootFocus : Root→Finset (HostEdge g)) (t : ℝ)
    (hPlan : ∀ p∈plan,p.1=rootCall p.1.root (rootFocus p.1.root) ∧ p.2=t)
    (hFuel : fuel≤L+1) (s₀ : ℕ) (hCutSize : 3*s₀+2≤K)
    (hSmall : D^s₀*t4CutP n≤1)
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
    (hRange : ∀ T∈os,∀ y∈faceVerts T,y<n)
    (hCut : ¬t4RootedBoundedSizeBad K σ n g)
    (hn : 0<(n:ℝ)) (hp : 0<t4CutP n) (hp1 : t4CutP n≤1)
    (hD : D=(n:ℝ)*(t4CutP n)^2) (hD1 : 1≤D) :
    ∃ (P Q : TrialSpine plan fuel get) (ts : List (ℕ×ℕ×ℕ)),
      ts.length≤P.path.length+Q.path.length ∧
      (ts.length<s₀ ∨
        let d := ts.length-s₀
        let S := ts.drop d
        let B := p3SmallBoundary S G.z G.y
        B.card≤2*s₀+2 ∧ B⊆({z.val,x.val,u.val,v.val}:Finset ℕ)∪((ts.take d).map Prod.fst).toFinset ∧
        ∃ (P' : DegreeRolePlan (B.card+s₀) s₀) (f : Fin (B.card+s₀)→Fin n)
          (a : Fin (B.card+s₀)×Fin (B.card+s₀)) (hB : ∀ x∈B,x<n),
          degreeEdgeLabels f a={G.z,G.y} ∧
          f∈degreePositiveChartEmbeddings (degreeLateSeedRoles B.card s₀) (degreeLateBoundaryPins B hB z)
            (insert a (degreeRoleEdges P')) g ∧
          (S.map (fun v=>({v.1,v.2.1,v.2.2}:Finset ℕ))=degreeRoleDecode P' f) ∧
          t4RootedTemplateCount (degreeLateSeedRoles B.card s₀) (degreeLateBoundaryPins B hB z)
            (insert a (degreeRoleEdges P')) g < (n:ℝ)^σ) := by
  let U : Finset ℕ := {z.val,x.val,u.val,v.val}
  let A : Finset ℕ := {z.val,x.val}
  have hSub : A⊆U := by
    intro w hw
    simp only [A,U,mem_insert,mem_singleton] at hw ⊢
    tauto
  obtain ⟨P,Q,born,hP,_,hZ,hI,hBorn,hY,hFree,hOwn,hMark⟩:=
    short_actual_roster_endpoints hi roots row hrow pre post q hSplit hN G seed U hO hInitial
  obtain ⟨ts,hDag,hLen,hPos,hLabels',hFace,hSync⟩:=
    p3_selected_spines_synchronized_chart hi rootFocus plan t hPlan hFuel hN U A hSub
      hReg hInside hAvoid P Q born hI hFree hBorn
  refine ⟨P,Q,ts,hLen,?_⟩
  by_cases hS : ts.length<s₀
  · exact Or.inl hS
  · right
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
    have hNo' (w : ℕ×ℕ×ℕ) (hw : w∈ts) :
        ¬(G.z∈({w.1,w.2.1,w.2.2}:Finset ℕ)∧G.y∈({w.1,w.2.1,w.2.2}:Finset ℕ)) := by
      obtain ⟨o,ho,he⟩:=hFace w hw
      exact he ▸ hNo o (List.mem_toFinset.mpr ho)
    exact p3_late_selected_count hCut hn hp hp1 hD hD1 hSmall hCutSize z U ts hDag
      (Nat.le_of_not_gt hS) hB (fun v hv=>⟨(hPos v hv).1,(hPos v hv).2.1⟩)
      G.z G.y (Or.inr hz) hOld hZY hExtra hNo' hi P Q (hReg _ P.origin) (hReg _ Q.origin) hN born
      (fun _ ha _ hb=>hI (List.mem_toFinset.mpr ha) (List.mem_toFinset.mpr hb)) hBorn
      (fun y=>(hLabels' y).mp) hSync q.1 hP hZ (hMark.imp And.right id)

end
end JSP960.TerminalDegreeAdaptive.ManySpines
#print axioms JSP960.TerminalDegreeAdaptive.ManySpines.p3_actual_first_extra_late_dichotomy
