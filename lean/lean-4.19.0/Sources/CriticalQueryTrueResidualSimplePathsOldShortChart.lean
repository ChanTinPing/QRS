module

public import CriticalQueryTrueResidualSimplePathsOldQuotient
@[expose] public section
namespace JSP960.TerminalDegreeAdaptive.ManySpines
open Finset TerminalInvariants RemovalProcess RemovalTerminalLaw BookJointSurvival BookPrivateCavity.SameM
open scoped Classical List
noncomputable section

def p3MarkerRoots (s : ℕ) : Finset (Fin (s+4)) := insert (Fin.last (s+3)) (pathRoleRootSet s)

def p3MarkerPins {s n : ℕ} (z x w : Fin n) (i : Fin (s+4)) := 
  if i=Fin.last (s+3) then w else pathRootPins z x i

theorem p3_old_marker_chart_bound
    {K n s : ℕ} {σ D : ℝ} {g : Graph} (hCut : ¬t4RootedBoundedSizeBad K σ n g)
    (hK : s+4≤K) (hn : 0<(n:ℝ)) (hp : 0<t4CutP n) (hp1 : t4CutP n≤1)
    (hD : D=(n:ℝ)*(t4CutP n)^2) (hD1 : 1≤D)
    (A B : Fin s→Fin (s+4)) (hA : ∀ i,A i<pathRoleChild s i) (hB : ∀ i,B i<pathRoleChild s i)
    (hNe : ∀ i,A i≠B i) (hBoth : ∀ i,¬((A i).val<2 ∧ (B i).val<2))
    (ρ : Fin (s+4)→Fin n) :
    t4RootedTemplateCount (p3MarkerRoots s) ρ (pathRoleEdges s A B) g <
      (n:ℝ)^σ*D^(s+1) := by
  let R := pathRoleRootSet s
  let S := p3MarkerRoots s
  let E := pathRoleEdges s A B
  have hNo : Fin.last (s+3)∉R := by
    rw [path_role_root_mem]
    simp
  have hC : (univ \ S).card=s+1 := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    have hr : R.card=2 := by simp [R,pathRoleRootSet]
    have hS : S.card=3 := by unfold S p3MarkerRoots; rw [card_insert_of_notMem hNo,hr]
    omega
  obtain ⟨hRow,hAnch⟩:=path_role_rows s A B hBoth
  have hQ (F : Finset (Fin (s+4))) (_ : F⊆univ \ S) :
      t4CutP n≤t4RootedLocalScale n (t4CutP n) S E F := by
    have hW := p3_old_marker_exposed_count R E (Fin.last (s+3)) Fin.le_last
      (path_role_edges_earlier s A B hA hB) hRow (path_role_no_root_child s A B) hAnch F
    have hU := degree_root_scale_deficit hn hp hp1 hD hW
    exact (show t4CutP n≤(t4CutP n)^1*D^F.card by
      rw [pow_one]
      exact le_mul_of_one_le_right hp.le (one_le_pow₀ hD1)).trans hU
  have h := t4_template_count_of_quotient_bound hCut hK hp hp.le S E (path_role_edges_earlier s A B hA hB) ρ hQ
  rw [hC,path_role_edges_card s A B hNe] at h
  refine h.trans_eq ?_
  rw [hD,mul_pow,←pow_mul]
  have he : 2*s+3=2*(s+1)+1 := by omega
  rw [he,pow_succ]
  field_simp
  ring

theorem p3_old_short_dag_chart
    {K n : ℕ} {σ D : ℝ} {g : Graph} (hCut : ¬t4RootedBoundedSizeBad K σ n g)
    (hn : 0<(n:ℝ)) (hp : 0<t4CutP n) (hp1 : t4CutP n≤1)
    (hD : D=(n:ℝ)*(t4CutP n)^2) (hD1 : 1≤D)
    (z x u v w : Fin n) (hN : ([z.val,x.val,u.val,v.val] : List ℕ).Nodup)
    (hSeed : edge z.val u.val∈g.toFinset ∧ edge u.val v.val∈g.toFinset ∧ edge x.val v.val∈g.toFinset)
    (ts : List (ℕ×ℕ×ℕ)) (hK : ts.length+4≤K) (hPosLen : 0<ts.length)
    (hDag : degreeDagTriples ({z.val,x.val,u.val,v.val}:Finset ℕ) ts)
    (hPos : ∀ t∈ts,edge t.1 t.2.1∈g.toFinset ∧ edge t.1 t.2.2∈g.toFinset)
    (hAnch : ∀ t∈ts,¬(t.2.1∈({z.val,x.val}:Finset ℕ) ∧ t.2.2∈({z.val,x.val}:Finset ℕ)))
    (hBound : ∀ y∈[z.val,x.val,u.val,v.val]++ts.map Prod.fst,y<n)
    (hLast : (ts.map Prod.fst).getLast?=some w.val)
    (xs : List Offer) (hXs : xs.map faceVerts=ts.map (fun t=>{t.1,t.2.1,t.2.2})) :
    let s := ts.length
    ∃ (A B : Fin s→Fin (s+4)) (f : Fin (s+4)→Fin n),
      (f ⟨2,by omega⟩).val=u.val ∧ (f ⟨3,by omega⟩).val=v.val ∧
      f∈degreePositiveChartEmbeddings (p3MarkerRoots s) (p3MarkerPins z x w) (pathRoleEdges s A B) g ∧
      xs.map faceVerts=degreeRoleDecode (fun i=>(pathRoleChild s i,A i,B i)) f ∧
      t4RootedTemplateCount (p3MarkerRoots s) (p3MarkerPins z x w) (pathRoleEdges s A B) g <
        (n:ℝ)^σ*D^(s+1) := by
  classical
  dsimp only
  let s := ts.length
  obtain ⟨A,B,f,hf,hLabel,hRows,hEdges,hT⟩ :=
    path_dag_ordered_code g z.val x.val u.val v.val hN hSeed ts hDag hPos hAnch n hBound
  have hUv : (f ⟨2,by omega⟩).val=u.val := by rw [hLabel]; rfl
  have hVv : (f ⟨3,by omega⟩).val=v.val := by rw [hLabel]; rfl
  refine ⟨A,B,f,hUv,hVv,?_,?_,?_⟩
  · refine degree_keep_subset_as_embedding _ _ _ _ _ hf ?_ hEdges
    intro i hi
    apply Fin.ext
    by_cases hm : i=Fin.last (s+3)
    · subst i
      unfold p3MarkerPins
      rw [ite_eq_left rfl,hLabel]
      have hFull : ([z.val,x.val,u.val,v.val]++ts.map Prod.fst).getLast?=some w.val := by
        rw [List.getLast?_append,hLast]
        rfl
      rw [List.get_eq_getElem]
      rw [List.getLast?_eq_getElem?] at hFull
      have hei : ([z.val,x.val,u.val,v.val]++ts.map Prod.fst).length-1=s+3 := by simp [s]
      rw [hei,List.getElem?_eq_getElem (by simp [s])] at hFull
      exact Option.some.inj hFull
    · rw [p3MarkerPins,ite_eq_right hm,hLabel]
      have hv : i.val<2 := (path_role_root_mem s i).mp ((mem_insert.mp hi).resolve_left hm)
      by_cases h0 : i.val=0
      · simp [List.get_eq_getElem,pathRootPins,h0]
      · have h1 : i.val=1 := by omega
        simp [List.get_eq_getElem,pathRootPins,h1]
  · unfold degreeRoleDecode
    rw [hXs]
    apply List.ext_get
    · simp
    · intro j hj hj'
      let i : Fin ts.length := ⟨j,by simpa using hj⟩
      have hh := hT i
      simp only [List.get_eq_getElem,List.getElem_map,List.getElem_ofFn]
      change {_,_,_}={_,_,_}
      rw [hh.1,hh.2.1,hh.2.2]
      rfl
  · exact p3_old_marker_chart_bound hCut hK hn hp hp1 hD hD1 A B
      (fun i=>(hRows i).1) (fun i=>(hRows i).2.1) (fun i=>(hRows i).2.2.1) (fun i=>(hRows i).2.2.2) _

end
end JSP960.TerminalDegreeAdaptive.ManySpines

#print axioms JSP960.TerminalDegreeAdaptive.ManySpines.p3_old_short_dag_chart
