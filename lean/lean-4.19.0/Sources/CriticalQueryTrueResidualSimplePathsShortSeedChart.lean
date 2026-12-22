module

public import CriticalQueryTrueResidualSimplePathsLayoutRoster
@[expose] public section
namespace JSP960.TerminalDegreeAdaptive
open Finset TerminalInvariants RemovalProcess RemovalTerminalLaw BookJointSurvival BookPrivateCavity.SameM
open scoped Classical
noncomputable section

 theorem p3_short_physical_seed_chart
    {K n : ℕ} {σ D : ℝ} {g : Graph} (hCut : ¬t4RootedBoundedSizeBad K σ n g)
    (hn : 0<(n:ℝ)) (hp : 0<t4CutP n) (hp1 : t4CutP n≤1)
    (hD : D=(n:ℝ)*(t4CutP n)^2) (hD1 : 1≤D)
    (z x : Fin n) (u v : ℕ) (hN : ([z.val,x.val,u,v] : List ℕ).Nodup)
    (hSeed : edge z.val u∈g.toFinset ∧ edge u v∈g.toFinset ∧ edge x.val v∈g.toFinset)
    (ts : List (ℕ×ℕ×ℕ)) (hK : ts.length+4≤K)
    (hDag : degreeDagTriples ({z.val,x.val,u,v}:Finset ℕ) ts)
    (hPos : ∀ t∈ts,edge t.1 t.2.1∈g.toFinset ∧ edge t.1 t.2.2∈g.toFinset)
    (hAnch : ∀ t∈ts,¬(t.2.1∈({z.val,x.val}:Finset ℕ) ∧ t.2.2∈({z.val,x.val}:Finset ℕ)))
    (hBound : ∀ w∈[z.val,x.val,u,v]++ts.map Prod.fst,w<n)
    (vNew vOld : ℕ) (hDistinct : vNew≠vOld)
    (hNew : vNew∈ts.map Prod.fst) (hOld : vOld∈[z.val,x.val,u,v]++ts.map Prod.fst)
    (hOut : vNew∉({z.val,x.val,u,v}:Finset ℕ))
    (hExtra : edge vNew vOld∈g.toFinset)
    (hNo : ∀ t∈ts,¬(vNew∈({t.1,t.2.1,t.2.2}:Finset ℕ)∧
        vOld∈({t.1,t.2.1,t.2.2}:Finset ℕ))) :
    let m := ts.length
    ∃ (A B : Fin m→Fin (m+4)) (f : Fin (m+4)→Fin n) (a : Fin (m+4)×Fin (m+4)),
      let E := insert a (pathRoleEdges m A B)
      f∈degreePositiveChartEmbeddings (pathRoleRootSet m) (pathRootPins z x) E g ∧
      (∀ j,(f (pathRoleChild m j)).val=(ts.get j).1 ∧
        (f (A j)).val=(ts.get j).2.1 ∧ (f (B j)).val=(ts.get j).2.2) ∧
      (f ⟨2,by omega⟩).val=u ∧ (f ⟨3,by omega⟩).val=v ∧
      degreeEdgeLabels f a={vNew,vOld} ∧
      t4RootedTemplateCount (pathRoleRootSet m) (pathRootPins z x) E g <
        (n:ℝ)^σ*((n:ℝ)^2*(t4CutP n)^3)*D^m*t4CutP n := by
  dsimp only
  let m := ts.length
  let Ls := [z.val,x.val,u,v]++ts.map Prod.fst
  obtain ⟨A,B,f,hf,hLabel,hRows,hEdges,hT⟩ :=
    path_dag_ordered_code g z.val x.val u v hN hSeed ts hDag hPos hAnch n hBound
  have hCode (y : ℕ) (hy : y∈Ls) : ∃ i : Fin (m+4),(f i).val=y := by
    obtain ⟨i,hi⟩:=List.get_of_mem hy
    let j := Fin.cast (show Ls.length=m+4 by simp [Ls,m]) i
    exact ⟨j,(hLabel j).trans hi⟩
  obtain ⟨j,hj⟩:=hCode vNew (List.mem_append_right _ hNew)
  obtain ⟨k,hk⟩:=hCode vOld hOld
  let a := degreeRoleNormalize j k
  have hjk : j≠k := fun he=>hDistinct (hj.symm.trans (he ▸ hk))
  have ha : a.1<a.2 := by
    rcases lt_or_gt_of_ne hjk with h|h
    · simpa [a,degreeRoleNormalize,min_eq_left h.le,max_eq_right h.le] using h
    · simpa [a,degreeRoleNormalize,min_eq_right h.le,max_eq_left h.le] using h
  have hExtraLabels : degreeEdgeLabels f a={vNew,vOld} := by
    rw [degree_normalize_preserves_labels,hj,hk]
  have hExtraHost : edge (f a.1).val (f a.2).val∈g.toFinset := by
    rw [degree_role_normalize_resource,hj,hk]
    exact hExtra
  have hInit (i : Fin (m+4)) (hi : i.val<4) : (f i).val∈({z.val,x.val,u,v}:Finset ℕ) := by
    rw [hLabel]
    have hh : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 := by omega
    rcases hh with hh|hh|hh|hh <;> simp [List.get_eq_getElem,hh]
  have hAR : ¬(a.1∈pathRoleRootSet m ∧ a.2∈pathRoleRootSet m) := by
    rintro ⟨ha,hb⟩
    have ha' := hInit a.1 ((path_role_root_mem _ _).mp ha |>.trans (by norm_num))
    have hb' := hInit a.2 ((path_role_root_mem _ _).mp hb |>.trans (by norm_num))
    have hv : vNew∈degreeEdgeLabels f a := by rw [hExtraLabels]; simp
    rcases mem_insert.mp hv with h|h
    · exact hOut (h.symm ▸ ha')
    · exact hOut ((mem_singleton.mp h).symm ▸ hb')
  have haN : a∉pathRoleEdges m A B := by
    intro h
    rcases mem_union.mp h with h|h
    · simp only [pathRoleSeed,mem_insert,mem_singleton] at h
      have he : degreeEdgeLabels f a⊆({z.val,x.val,u,v}:Finset ℕ) := by
        intro y hy
        have hp : (a.1.val<4)∧(a.2.val<4) := by
          have hmod := Nat.mod_le 1 (m+4)
          rcases h with he|he|he <;> rw [he] <;> dsimp <;> omega
        simp only [degreeEdgeLabels,mem_insert,mem_singleton] at hy
        exact hy.elim (fun he=>he.symm ▸ hInit _ hp.1) (fun he=>he.symm ▸ hInit _ hp.2)
      exact hOut (he (by rw [hExtraLabels]; simp))
    · obtain ⟨i,_,hi⟩:=mem_biUnion.mp h
      have hT' := hT i
      have hc' : (f (pathRoleChild m i)).val=(ts.get i).1 := hT'.1
      have he : degreeEdgeLabels f a⊆{(ts.get i).1,(ts.get i).2.1,(ts.get i).2.2} := by
        simp only [pathRoleBirthPair,mem_insert,mem_singleton] at hi
        rcases hi with he|he <;> rw [he,degreeEdgeLabels] <;> simp only [hc',hT'.2.1,hT'.2.2] <;>
          intro w hw <;> simp only [mem_insert,mem_singleton] at hw ⊢ <;> tauto
      exact hNo _ (List.get_mem ts i) ⟨he (by rw [hExtraLabels]; simp),he (by rw [hExtraLabels]; simp)⟩
  have hPins (i : Fin (m+4)) (hi : i∈pathRoleRootSet m) : f i=pathRootPins z x i := by
    apply Fin.ext
    rw [hLabel]
    have hi' := (path_role_root_mem _ _).mp hi
    by_cases hh : i.val=0
    · simp [List.get_eq_getElem,pathRootPins,hh]
    · have hh' : i.val=1 := by omega
      simp [List.get_eq_getElem,pathRootPins,hh']
  have hRows' := path_role_rows m A B (fun j=>(hRows j).2.2.2)
  have hu' : (f ⟨2,by omega⟩).val=u := by rw [hLabel]; rfl
  have hv' : (f ⟨3,by omega⟩).val=v := by rw [hLabel]; rfl
  refine ⟨A,B,f,a,?_,hT,hu',hv',hExtraLabels,?_⟩
  · unfold degreePositiveChartEmbeddings liveRootedExtensions
    apply mem_filter.mpr
    refine ⟨by simpa [t4RootedRoster] using And.intro hf hPins,?_⟩
    intro e he
    obtain ⟨d,hd,rfl⟩:=mem_image.mp he
    exact List.mem_toFinset.mp ((mem_insert.mp hd).elim (fun h=>h.symm ▸ hExtraHost) (hEdges _))
  · exact path_short_internal_cut_count hCut hK hn hp hp1 hD hD1 _ _ _
      (path_role_edges_earlier m A B (fun j=>(hRows j).1) (fun j=>(hRows j).2.1))
      ha haN hRows'.1 (path_role_no_root_child m A B) hRows'.2 hAR
      (path_role_edges_card m A B (fun j=>(hRows j).2.2.1)) (path_role_root_complement_card m) _

end
end JSP960.TerminalDegreeAdaptive


#print axioms JSP960.TerminalDegreeAdaptive.p3_short_physical_seed_chart
