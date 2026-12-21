module

public import CriticalQueryTrueResidualSimplePathsOldShortChart
@[expose] public section
namespace JSP960.TerminalDegreeAdaptive.ManySpines
open Finset TerminalInvariants RemovalProcess RemovalTerminalLaw BookJointSurvival BookPrivateCavity.SameM
open BookSingleSurvival Catalog Visits Chronological CanonicalDefect SeedOrigin
open SeedAndAncestors ScaffoldClosure PriorCompetition PathLayout EncodedBudget LongBin
open scoped Classical List
noncomputable section
universe u
variable {Root : Type u} {os : List Offer} {L : ℕ} {g : Graph}
local instance : DecidableEq Offer := Classical.decEq _

abbrev P3MarkerCode (s : ℕ) := (Fin s→Fin (s+4))×(Fin s→Fin (s+4))

def p3MarkerDecode {s n : ℕ} (C : P3MarkerCode s) (f : Fin (s+4)→Fin n) : List (Finset ℕ) :=
  degreeRoleDecode (fun i=>(pathRoleChild s i,C.1 i,C.2 i)) f

def P3OldShortWordChart (g : Graph) {n : ℕ} (s : ℕ) (σ D : ℝ) (z x w : Fin n) (u v : ℕ)
    (xs : List Offer) : Prop :=
  ∃ (C : P3MarkerCode s) (f : Fin (s+4)→Fin n),
    (f ⟨2,by omega⟩).val=u ∧ (f ⟨3,by omega⟩).val=v ∧
    f∈degreePositiveChartEmbeddings (p3MarkerRoots s) (p3MarkerPins z x w) (pathRoleEdges s C.1 C.2) g ∧
    xs.map faceVerts=p3MarkerDecode C f ∧
    t4RootedTemplateCount (p3MarkerRoots s) (p3MarkerPins z x w) (pathRoleEdges s C.1 C.2) g <
      (n:ℝ)^σ*D^(s+1)

theorem p3_actual_old_short_word_chart
    {K n : ℕ} {σ D : ℝ} (hCut : ¬t4RootedBoundedSizeBad K σ n g)
    (hn : 0<(n:ℝ)) (hp : 0<t4CutP n) (hp1 : t4CutP n≤1)
    (hD : D=(n:ℝ)*(t4CutP n)^2) (hD1 : 1≤D)
    (c : Call Root g os L) (hc : Regular (physicalCall c))
    (z x u v w : Fin n) (hN : ([z.val,x.val,u.val,v.val] : List ℕ).Nodup)
    (hSeed : edge z.val u.val∈g.toFinset ∧ edge u.val v.val∈g.toFinset ∧ edge x.val v.val∈g.toFinset)
    (hInside : focusInside c ({z.val,x.val,u.val,v.val}:Finset ℕ))
    (hAvoid : ∀ e∈(physicalCall c).focus,¬(e.1∈({z.val,x.val}:Finset ℕ) ∧ e.2∈({z.val,x.val}:Finset ℕ)))
    (hi : ∀ T∈os,Eligible g T) (hRange : ∀ T∈os,∀ y∈faceVerts T,y<n)
    (fuel : ℕ) (p : List (OfferType os)) (hK : p.length+4≤K)
    (hP : DegreeRingOldPath c ({z.val,x.val,u.val,v.val}:Finset ℕ) fuel w.val p) :
    P3OldShortWordChart g p.length σ D z x w u.val v.val (p.map Subtype.val) := by
  classical
  let U : Finset ℕ := {z.val,x.val,u.val,v.val}
  let A : Finset ℕ := {z.val,x.val}
  obtain ⟨get,born,hC,hBorn,hFresh,hLast⟩:=hP
  let zs := (ancestryAddresses c p).map born
  have hA : A⊆U := by intro y hy; simp only [A,U,mem_insert,mem_singleton] at hy ⊢; tauto
  obtain ⟨es,hChart,hAnch⟩:=path_parent_chart_one_anchor hi c get fuel 1 p hC hc U none hInside
    A hA hAvoid (by simp) born hBorn hFresh
  obtain ⟨ts,hl,hz,hFace,hCausal,hPos⟩:=
    path_parent_chart_causal_triples g U none zs es (p.map Subtype.val) hChart A hAnch
  have hs : ts.length=p.length := by simpa [zs,ancestry_length] using hl
  have hLast' : (ts.map Prod.fst).getLast?=some w.val := hz.symm ▸ hLast
  have hPositive : 0<ts.length := by
    cases he : ts with
    | nil => simp [he] at hLast'
    | cons t cs => simp [he]
  have hB (y : ℕ) (hy : y∈[z.val,x.val,u.val,v.val]++ts.map Prod.fst) : y<n := by
    rcases List.mem_append.mp hy with h|h
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl|rfl|rfl <;> exact Fin.isLt _
    · rw [hz] at h
      obtain ⟨o,ho,he⟩:=List.mem_map.mp h
      exact he ▸ hRange o.2.val (List.mem_toFinset.mp o.2.property) _ (born_label_mem (hBorn o ho))
  obtain ⟨P,Q,f,hU,hV,hf,hWord,hCount⟩:=
    p3_old_short_dag_chart hCut hn hp hp1 hD hD1 z x u v w hN hSeed ts (by omega) hPositive
      (degree_dag_of_causal U none ts hCausal) (fun t ht=>⟨(hPos t ht).2.2.1,(hPos t ht).2.2.2.1⟩)
      (fun t ht=>(hPos t ht).2.2.2.2)
      hB hLast' (p.map Subtype.val) hFace
  rw [←hs]
  exact ⟨⟨P,Q⟩,f,hU,hV,hf,hWord,hCount⟩

end
end JSP960.TerminalDegreeAdaptive.ManySpines

