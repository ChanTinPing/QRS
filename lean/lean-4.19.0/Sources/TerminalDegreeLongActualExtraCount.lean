module

public import TerminalDegreeShortActualExtraCount
public import TerminalDegreeActualForkChains
@[expose] public section

/-! Exact candidate labels for a bounded late first-extra fork. The
only geometric input about the two marks is backward coverage in
the retained ordinary-parent DAG. -/
namespace JSP960.TerminalDegreeAdaptive
open Finset Relation JSP960.RemovalProcess JSP960.RemovalTerminalLaw JSP960.TerminalInvariants
open JSP960.BookPrivateCavity.SameM JSP960.BookJointSurvival
noncomputable section

def degreeLateSeedRoles (B L : ℕ) : Finset (Fin (B+L)) :=
  univ.filter (fun i=>i.val<B)

theorem degree_late_seed_free_card (B L : ℕ) :
    (univ \ degreeLateSeedRoles B L).card=L := by
  classical
  let C : Finset (Fin (B+L)) := univ \ degreeLateSeedRoles B L
  let f (i : Fin L) : C := ⟨⟨B+i.val,by have h:=i.2; omega⟩,by
    simp [C,degreeLateSeedRoles]⟩
  have hI : Function.Injective f := by
    intro i j he
    apply Fin.ext
    have h := congrArg (fun x : C=>x.val.val) he
    change B+i.val=B+j.val at h
    omega
  have hS : Function.Surjective f := by
    intro i
    have hx : i.val∉degreeLateSeedRoles B L := (mem_sdiff.mp i.2).2
    have hB : B ≤ i.val.val := Nat.le_of_not_gt (fun hh=>hx (mem_filter.mpr ⟨mem_univ _,hh⟩))
    have hN : i.val.val-B<L := by have h:=i.val.2; omega
    refine ⟨⟨i.val.val-B,hN⟩,?_⟩
    apply Subtype.ext
    apply Fin.ext
    change B+(i.val.val-B)=i.val.val
    omega
  simpa only [Fintype.card_fin,Fintype.card_coe] using
    (Fintype.card_congr (Equiv.ofBijective f ⟨hI,hS⟩)).symm

theorem degree_role_vertex_indegree {k m : ℕ} (P : DegreeRolePlan k m)
    (hI : Function.Injective (fun j=>(P j).1)) (h1 : ∀ i,(P i).2.1<(P i).1)
    (h2 : ∀ i,(P i).2.2<(P i).1) (v : Fin k) :
    #({e∈degreeRoleEdges P | e.2=v})≤2 := by
  classical
  let S := ({e∈degreeRoleEdges P | e.2=v}:Finset (Fin k×Fin k))
  change S.card≤2
  by_cases he : ∃ i,(P i).1=v
  · obtain ⟨i,hi⟩:=he
    have hS : S⊆degreeRoleRow P i := by
      intro z hz
      obtain ⟨hE,hV⟩:=mem_filter.mp hz
      obtain ⟨j,_,hJ⟩:=mem_biUnion.mp hE
      have hm := degree_role_row_mem_child P j (h1 j) (h2 j) hJ
      have hh := hI (hm.symm.trans (hV.trans hi.symm))
      subst j
      exact hJ
    exact (card_le_card hS).trans
      ((card_insert_le _ _).trans (by simp))
  · have hS : S=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro z hz
      obtain ⟨hE,hV⟩:=mem_filter.mp hz
      obtain ⟨j,_,hJ⟩:=mem_biUnion.mp hE
      exact he ⟨j,(degree_role_row_mem_child P j (h1 j) (h2 j) hJ).symm.trans hV⟩
    simp [hS]

def degreeLateBoundaryPins {n L : ℕ} (U : Finset ℕ) (hU : ∀ v∈U,v<n)
    (w : Fin n) (i : Fin (U.card+L)) : Fin n :=
  if h : i.val<U.card then
    ⟨U.toList[i.val]'(by simpa using h),hU _ (mem_toList.mp (List.getElem_mem (by simpa using h)))⟩
  else w

theorem degree_long_first_extra_cut_chart
    {K n L : ℕ} {σ D : ℝ} {g : Graph}
    (hCut : ¬t4RootedBoundedSizeBad K σ n g) (hn : 0<(n:ℝ))
    (hp : 0<t4CutP n) (hp1 : t4CutP n≤1)
    (hD : D=(n:ℝ)*(t4CutP n)^2) (hD1 : 1≤D) (hSmall : D^L*t4CutP n≤1)
    (U : Finset ℕ) (hk : U.card+L≤K) (hU : ∀ v∈U,v<n) (w : Fin n)
    (ts : List (ℕ×ℕ×ℕ)) (hLen : ts.length=L) (hDag : degreeDagTriples U ts)
    (hBound : ∀ v∈ts.map Prod.fst,v<n)
    (hPos : ∀ v∈ts,edge v.1 v.2.1∈g.toFinset ∧ edge v.1 v.2.2∈g.toFinset)
    (z y : ℕ) (hz : z∈U.toList++ts.map Prod.fst) (hy : y∈U.toList++ts.map Prod.fst)
    (hzy : z≠y) (hExtra : edge z y∈g.toFinset)
    (hNo : ∀ v∈ts,¬(z∈({v.1,v.2.1,v.2.2}:Finset ℕ)∧y∈({v.1,v.2.1,v.2.2}:Finset ℕ)))
    (hReach : ∀ v∈ts.map Prod.fst,∃ t,(t=z∨t=y) ∧ ReflTransGen (degreeTripleParent ts) t v) :
    ∃ (P : DegreeRolePlan (U.card+L) L) (f : Fin (U.card+L)→Fin n) (a : Fin (U.card+L)×Fin (U.card+L)),
      degreeEdgeLabels f a={z,y} ∧
      f∈degreePositiveChartEmbeddings (degreeLateSeedRoles U.card L) (degreeLateBoundaryPins U hU w)
        (insert a (degreeRoleEdges P)) g ∧
      (∀ i,(f (P i).1).val=(ts.get (Fin.cast hLen.symm i)).1 ∧
        (f (P i).2.1).val=(ts.get (Fin.cast hLen.symm i)).2.1 ∧
        (f (P i).2.2).val=(ts.get (Fin.cast hLen.symm i)).2.2) ∧
      t4RootedTemplateCount (degreeLateSeedRoles U.card L) (degreeLateBoundaryPins U hU w)
        (insert a (degreeRoleEdges P)) g < (n:ℝ)^σ := by
  classical
  let labs := U.toList++ts.map Prod.fst
  let R := degreeLateSeedRoles U.card L
  let ρ := degreeLateBoundaryPins (L:=L) U hU w
  have hLab (v : ℕ) (hv : v∈labs) : v<n := by
    rcases List.mem_append.mp hv with hu|ht
    · exact hU v (mem_toList.mp hu)
    · exact hBound v ht
  have hk' : labs.length=U.card+L := by simp [labs,hLen]
  obtain ⟨P,f,hI,hLabel,hP,hParents,hE⟩:=
    degree_dag_code_resize g U U.toList (by simp) (nodup_toList U) ts hDag hPos n hLab hk' hLen
  let E := degreeRoleEdges P
  have hA (v : ℕ) (hv : v∈labs) : ∃ j : Fin (U.card+L),(f j).val=v := by
    obtain ⟨i,hi,hV⟩:=List.getElem_of_mem hv
    let j : Fin (U.card+L) := ⟨i,hk' ▸ hi⟩
    exact ⟨j,(hLabel j).trans hV⟩
  obtain ⟨Z,hZ⟩:=hA z hz
  obtain ⟨Y,hY⟩:=hA y hy
  let a := degreeRoleNormalize Z Y
  have hPair : degreeEdgeLabels f a={z,y} := by unfold a; rw [degree_normalize_preserves_labels,hZ,hY]
  have ha : a.1<a.2 := by
    have hNe : Z≠Y := fun h=>hzy (hZ.symm.trans (h ▸ hY))
    rcases lt_or_gt_of_ne hNe with h|h
    · simp [a,degreeRoleNormalize,min_eq_left h.le,max_eq_right h.le,h]
    · simp [a,degreeRoleNormalize,min_eq_right h.le,max_eq_left h.le,h]
  have hx : a∉E := by
    intro h0
    obtain ⟨j,h⟩:=degree_role_labels_in_own_face P f h0
    rw [hPair,(hParents j).1,(hParents j).2.1,(hParents j).2.2] at h
    exact hNo _ (List.get_mem _ _) ⟨h (by simp),h (by simp)⟩
  have hI' : Function.Injective (fun i=>(P i).1) := by
    intro i j he
    have h := congrArg Fin.val he
    change (P i).1.val=(P j).1.val at h
    rw [(hP i).1,(hP j).1] at h
    apply Fin.ext
    omega
  have h1 := fun i=>(hP i).2.1
  have h2 := fun i=>(hP i).2.2.1
  have hRow : ∀ v∉R,#({e∈E | e.2=v})≤2 := fun v _=>degree_role_vertex_indegree P hI' h1 h2 v
  have hFree : ∀ e∈E,e.2∉R := by
    intro e he hm
    obtain ⟨j,_,hj⟩:=mem_biUnion.mp he
    have hChild := degree_role_row_mem_child P j (h1 j) (h2 j) hj
    have hR := (mem_filter.mp hm).2
    rw [hChild,(hP j).1,length_toList] at hR
    omega
  let role (v : ℕ) : Fin (U.card+L) := if h : ∃ j : Fin (U.card+L),(f j).val=v then Classical.choose h else Z
  have hRole (j : Fin (U.card+L)) (v : ℕ) (h : (f j).val=v) : role v=j := by
    have hh : ∃ j : Fin (U.card+L),(f j).val=v := ⟨j,h⟩
    unfold role
    rw [dite_eq_left hh]
    exact hI (Fin.ext ((Classical.choose_spec hh).trans h.symm))
  have hStep (v u : ℕ) (h : degreeTripleParent ts v u) : (role u,role v)∈E := by
    obtain ⟨j,hj,hv,hu⟩:=h
    obtain ⟨i,hi,hVal⟩:=List.getElem_of_mem hj
    let k : Fin L := ⟨i,hLen ▸ hi⟩
    have hP' := hParents k
    change _=(ts.get ⟨i,hi⟩).1 ∧ _=(ts.get ⟨i,hi⟩).2.1 ∧ _=(ts.get ⟨i,hi⟩).2.2 at hP'
    have hV : role v=(P k).1 := hRole _ v (hP'.1.trans (congrArg Prod.fst hVal |>.trans hv))
    rcases hu with hu|hu
    · have hU' : role u=(P k).2.1 := hRole _ u (hP'.2.1.trans ((congrArg (fun x=>x.2.1) hVal).trans hu))
      rw [hV,hU']
      apply mem_biUnion.mpr
      refine ⟨k,mem_univ _,mem_insert.mpr (Or.inl ?_)⟩
      simp [degreeRoleNormalize,min_eq_right (h1 k).le,max_eq_left (h1 k).le]
    · have hU' : role u=(P k).2.2 := hRole _ u (hP'.2.2.trans ((congrArg (fun x=>x.2.2) hVal).trans hu))
      rw [hV,hU']
      apply mem_biUnion.mpr
      refine ⟨k,mem_univ _,mem_insert_of_mem (mem_singleton.mpr ?_)⟩
      simp [degreeRoleNormalize,min_eq_right (h2 k).le,max_eq_left (h2 k).le]
  have hTopo (k : Fin (U.card+L)) (hk : k∉R) :
      ∃ x,(x=a.1∨x=a.2) ∧ ReflTransGen (fun x y=>(y,x)∈E) x k := by
    have hkB : U.card≤k.val := by simpa [R,degreeLateSeedRoles] using hk
    have hkT : k.val-U.card<ts.length := by have hh:=k.2; omega
    have hLabelT : (f k).val∈ts.map Prod.fst := by
      rw [hLabel]
      have ht : k.val=(k.val-U.card)+U.toList.length := by simp; omega
      change labs[k.val]'(hk'.symm ▸ k.2)∈ts.map Prod.fst
      have hh : k.val≥U.toList.length := by simpa using hkB
      dsimp only [labs]
      rw [List.getElem_append_right hh]
      exact List.getElem_mem _
    obtain ⟨m,hm,hChain⟩:=hReach _ hLabelT
    have hh : ReflTransGen (fun x y=>(y,x)∈E) (role m) (role (f k).val) :=
      hChain.lift role (fun a b hh=>hStep a b hh)
    rw [hRole k _ rfl] at hh
    have hMark : role m=a.1 ∨ role m=a.2 := by
      rcases hm with rfl|rfl
      · rw [hRole Z _ hZ]
        rcases le_total Z Y with h|h
        · exact Or.inl (by simp [a,degreeRoleNormalize,min_eq_left h])
        · exact Or.inr (by simp [a,degreeRoleNormalize,max_eq_left h])
      · rw [hRole Y _ hY]
        rcases le_total Z Y with h|h
        · exact Or.inr (by simp [a,degreeRoleNormalize,max_eq_right h])
        · exact Or.inl (by simp [a,degreeRoleNormalize,min_eq_right h])
    exact ⟨role m,hMark,hh⟩
  refine ⟨P,f,a,hPair,?_,hParents,?_⟩
  · apply degree_keep_subset_as_embedding g R ρ f _ hI
    · intro i hi
      have hiB := (mem_filter.mp hi).2
      apply Fin.ext
      rw [hLabel]
      unfold ρ degreeLateBoundaryPins
      simp only [dite_eq_left hiB]
      exact List.getElem_append_left (by simpa using hiB)
    · intro e he
      rcases mem_insert.mp he with rfl|he
      · dsimp only [a]
        simpa only [degree_role_normalize_resource,hZ,hY] using hExtra
      · exact hE e he
  · apply degree_long_internal_cut_count hCut hk hn hp hp1 hD hD1 hSmall R E a
      (degree_role_edges_orientation P h1 h2) ha hx
      (degree_role_edge_count_exact P hI' h1 h2 (fun j=>(hP j).2.2.2))
      (degree_late_seed_free_card U.card L) hFree hRow hTopo ρ

#print axioms degree_long_first_extra_cut_chart
end
end JSP960.TerminalDegreeAdaptive
