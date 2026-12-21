module

public import CriticalQueryTrueResidualSimplePathsSmallBoundary
@[expose] public section
namespace JSP960.TerminalDegreeAdaptive.ManySpines
open Finset Relation TerminalInvariants RemovalProcess BookJointSurvival RemovalTerminalLaw
open BookPrivateCavity.SameM
open scoped Classical List
noncomputable section

/-- A suffix of length s0 costs a factor n^sigma once its old labels
are fixed. The old boundary is an explicit small subset of the prefix
inventory and contains no remaining unknown label. -/
theorem p3_late_suffix_chart
    {K n s₀ : ℕ} {σ D : ℝ} {g : Graph}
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
    (hReach : ∀ v∈(ts.drop (ts.length-s₀)).map Prod.fst,
      ∃ x,(x=z∨x=y) ∧ ReflTransGen (degreeTripleParent (ts.drop (ts.length-s₀))) x v) :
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
  dsimp only
  let d := ts.length-s₀
  let S := ts.drop d
  let B := p3SmallBoundary S z y
  have hl : S.length=s₀ := by simp [S,d,Nat.sub_sub_self hs]
  obtain ⟨hSize,hSub,hDo,hZ,hY⟩:=p3_small_boundary_fin U ts hDag d z y hz hy
  change B.card≤2*S.length+2 at hSize
  rw [hl] at hSize
  have hB (x) (hx : x∈B) : x<n := by
    rcases mem_union.mp (hSub hx) with hU|hU
    · exact hBound _ (mem_union_left _ hU)
    · obtain ⟨v,hv,he⟩:=List.mem_map.mp (List.mem_toFinset.mp hU)
      exact hBound _ (mem_union_right _
        (List.mem_toFinset.mpr (List.mem_map.mpr ⟨v,List.mem_of_mem_take hv,he⟩)))
  have hBs (v : ℕ) (hv : v∈S.map Prod.fst) : v<n := by
    obtain ⟨t,ht,he⟩:=List.mem_map.mp hv
    exact hBound _ (mem_union_right _ (List.mem_toFinset.mpr
      (List.mem_map.mpr ⟨t,List.mem_of_mem_drop ht,he⟩)))
  obtain ⟨P,f,a,he,hf,hParents,ht⟩:=degree_long_first_extra_cut_chart hCut hn hp hp1 hD hD1 hSmall
    B (by omega) hB w S hl hDo hBs (fun v hv=>hPos v (List.mem_of_mem_drop hv)) z y hZ hY hzy hExtra
    (fun v hv=>hNo v (List.mem_of_mem_drop hv)) hReach
  refine ⟨hSize,hSub,P,f,a,hB,he,hf,?_,ht⟩
  unfold degreeRoleDecode
  apply List.ext_get
  · simp [S,d,Nat.sub_sub_self hs]
  · intro j hj hj'
    have hJ : j<s₀ := by simpa [S,d,Nat.sub_sub_self hs] using hj
    have h' := hParents ⟨j,hJ⟩
    simp only [List.get_eq_getElem,List.getElem_map,List.getElem_ofFn]
    change {_,_,_}={_,_,_}
    rw [h'.1,h'.2.1,h'.2.2]
    rfl

end
end JSP960.TerminalDegreeAdaptive.ManySpines

