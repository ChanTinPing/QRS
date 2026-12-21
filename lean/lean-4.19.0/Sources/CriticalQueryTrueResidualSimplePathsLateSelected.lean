module

public import CriticalQueryTrueResidualSimplePathsLateChart
@[expose] public section
namespace JSP960.TerminalDegreeAdaptive.ManySpines
open Finset Relation TerminalInvariants RemovalProcess BookJointSurvival RemovalTerminalLaw
open BookPrivateCavity.SameM BookSingleSurvival Catalog Visits SeedAndAncestors ScaffoldClosure PriorCompetition
open scoped Classical List
noncomputable section
universe u
variable {Root : Type u} {os : List Offer} {L : ℕ}
variable {g : Graph} {plan : List (Call Root g os L × ℝ)} {fuel : ℕ} {get : Address Root g os L→ℝ}
theorem p3_late_selected_count
    {K n s₀ : ℕ} {σ D : ℝ}
    (hCut : ¬t4RootedBoundedSizeBad K σ n g) (hn : 0<(n:ℝ))
    (hp : 0<t4CutP n) (hp1 : t4CutP n≤1)
    (hD : D=(n:ℝ)*(t4CutP n)^2) (hD1 : 1≤D) (hSmall : D^s₀*t4CutP n≤1)
    (hK : 3*s₀+2≤K) (w : Fin n)
    (U : Finset ℕ) (ts : List (ℕ×ℕ×ℕ)) (hDag : degreeDagTriples U ts)
    (hs : s₀≤ts.length)
    (hBound : ∀ v∈U ∪ (ts.map Prod.fst).toFinset,v<n)
    (hPos : ∀ v∈ts,edge v.1 v.2.1∈g.toFinset ∧ edge v.1 v.2.2∈g.toFinset)
    (z y : ℕ) (hz : z∈U ∨ z∈ts.map Prod.fst) (hy : y∈U ∨ y∈ts.map Prod.fst)
    (hzy : z≠y) (hExtra : edge z y∈g.toFinset)
    (hNo : ∀ v∈ts,¬(z∈({v.1,v.2.1,v.2.2}:Finset ℕ)∧y∈({v.1,v.2.1,v.2.2}:Finset ℕ)))
    (hi : ∀ T∈os,Eligible g T) (P Q : TrialSpine plan fuel get)
    (hPReg : Regular (physicalCall P.start)) (hQReg : Regular (physicalCall Q.start))
    (hN : (trialsTrace plan fuel get).Nodup)
    (born : Address Root g os L→ℕ)
    (hI : ∀ a∈addresses P Q, ∀ b∈addresses P Q, born a=born b → a=b)
    (hBorn : ∀ o∈addresses P Q,BornOver o (born o))
    (hInventory : ∀ y,y∈ts.map Prod.fst → ∃ o∈addresses P Q,born o=y)
    (hSync : ∀ o∈addresses P Q,∃ w∈ts,born o=w.1 ∧
      faceVerts o.2.1=({w.1,w.2.1,w.2.2}:Finset ℕ))
    (l : Address Root g os L) (hl : P.addresses.getLast?=some l) (hz' : born l=z)
    (hQ : Q.addresses=[] ∨ ∃ q,Q.addresses.getLast?=some q ∧ born q=y) :
    let d := ts.length-s₀
    let S := ts.drop d
    let B := p3SmallBoundary S z y
    B.card≤2*s₀+2 ∧ B⊆U∪((ts.take d).map Prod.fst).toFinset ∧
    ∃ (P : DegreeRolePlan (B.card+s₀) s₀) (f : Fin (B.card+s₀)→Fin n)
      (a : Fin (B.card+s₀)×Fin (B.card+s₀)) (hB : ∀ x∈B,x<n),
      degreeEdgeLabels f a={z,y} ∧
      f∈degreePositiveChartEmbeddings (degreeLateSeedRoles B.card s₀) (degreeLateBoundaryPins B hB w)
        (insert a (degreeRoleEdges P)) g ∧
      (S.map (fun v=>({v.1,v.2.1,v.2.2}:Finset ℕ))=degreeRoleDecode P f) ∧
      t4RootedTemplateCount (degreeLateSeedRoles B.card s₀) (degreeLateBoundaryPins B hB w)
        (insert a (degreeRoleEdges P)) g < (n:ℝ)^σ := by
  apply p3_late_suffix_chart hCut hn hp hp1 hD hD1 hSmall hK w U ts hDag hs hBound hPos z y hz hy hzy hExtra hNo
  intro v hv
  have hV : v∈ts.map Prod.fst := by
    obtain ⟨a,ha,he⟩:=List.mem_map.mp hv
    exact List.mem_map.mpr ⟨a,List.mem_of_mem_drop ha,he⟩
  have hr := (p3_stage_dropped_birth U ts hDag (ts.length-s₀) v hV).mpr hv
  obtain ⟨x,hx,hR⟩:=p3_two_spine_suffix_connects_marks hi P Q hPReg hQReg hN born hI
    hBorn U ts hDag hInventory hSync l hl y hQ _ v hV hr
  exact ⟨x,(hz' ▸ hx),p3_stage_suffix_lift U ts hDag _ hR⟩

end
end JSP960.TerminalDegreeAdaptive.ManySpines
