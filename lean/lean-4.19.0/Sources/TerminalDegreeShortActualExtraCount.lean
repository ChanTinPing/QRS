module

public import TerminalDegreeFirstExtraForkChart
public import TerminalDegreeDAGRoleCode
public import TerminalDegreeInternalCutCount
public import TerminalDegreeShortMarkerAttachment
@[expose] public section

/-! The short first-extra chart contributes exactly one extra positive
test beyond the seed and two edges per genuine birth. Its seed
neighbor has not been frozen, so the bound is normalized later by the
actual number of neighbors of the fixed query vertex. -/
namespace JSP960.TerminalDegreeAdaptive
open Finset JSP960.RemovalProcess JSP960.RemovalTerminalLaw JSP960.TerminalInvariants
open JSP960.BookPrivateCavity.SameM JSP960.BookJointSurvival
noncomputable section

theorem degree_dag_code_resize (g : Graph) (U : Finset ℕ)
    (roots : List ℕ) (hRoots : roots.toFinset=U) (hN : roots.Nodup)
    (ts : List (ℕ×ℕ×ℕ)) (h : degreeDagTriples U ts)
    (hPos : ∀ t∈ts,edge t.1 t.2.1∈g.toFinset ∧ edge t.1 t.2.2∈g.toFinset)
    (n : ℕ) (hBound : ∀ z∈roots++ts.map Prod.fst,z<n)
    {k m : ℕ} (hk : (roots++ts.map Prod.fst).length=k) (hm : ts.length=m) :
    ∃ (P : DegreeRolePlan k m) (f : Fin k→Fin n),
      Function.Injective f ∧ (∀ i,(f i).val=(roots++ts.map Prod.fst).get (Fin.cast hk.symm i)) ∧
      (∀ i,(P i).1.val=roots.length+i.val ∧ (P i).2.1<(P i).1 ∧
        (P i).2.2<(P i).1 ∧ (P i).2.1≠(P i).2.2) ∧
      (∀ i,(f (P i).1).val=(ts.get (Fin.cast hm.symm i)).1 ∧
        (f (P i).2.1).val=(ts.get (Fin.cast hm.symm i)).2.1 ∧
        (f (P i).2.2).val=(ts.get (Fin.cast hm.symm i)).2.2) ∧
      (∀ v∈degreeRoleEdges P,edge (f v.1).val (f v.2).val∈g.toFinset) := by
  subst k
  subst m
  exact degree_dag_ordered_code g U roots hRoots hN ts h hPos n hBound

def degreeEdgeLabels {k n : ℕ} (f : Fin k→Fin n) (e : Fin k×Fin k) : Finset ℕ :=
  {(f e.1).val,(f e.2).val}

theorem degree_normalize_preserves_labels {k n : ℕ} (f : Fin k→Fin n)
    (i j : Fin k) :
    degreeEdgeLabels f (degreeRoleNormalize i j) = {(f i).val,(f j).val} := by
  rcases le_total i j with h|h
  · simp [degreeEdgeLabels,degreeRoleNormalize,min_eq_left h,max_eq_right h]
  · simp only [degreeEdgeLabels,degreeRoleNormalize,min_eq_right h,max_eq_left h]
    ext v
    simp only [mem_insert,mem_singleton,or_comm]

theorem degree_role_labels_in_own_face {k m n : ℕ} (P : DegreeRolePlan k m)
    (f : Fin k→Fin n) {e : Fin k×Fin k} (he : e∈degreeRoleEdges P) :
    ∃ j : Fin m,degreeEdgeLabels f e⊆{(f (P j).1).val,(f (P j).2.1).val,(f (P j).2.2).val} := by
  classical
  obtain ⟨j,_,hJ⟩:=mem_biUnion.mp he
  refine ⟨j,?_⟩
  rcases mem_insert.mp hJ with h|h
  · rw [h,degree_normalize_preserves_labels]
    intro v hv
    simp only [mem_insert,mem_singleton] at hv ⊢
    tauto
  · rw [mem_singleton.mp h,degree_normalize_preserves_labels]
    intro v hv
    simp only [mem_insert,mem_singleton] at hv ⊢
    tauto

def degreeInternalShortPins {m n : ℕ} (u : Fin n) : Fin (m+3)→Fin n := fun _=>u

theorem degree_short_first_extra_cut_chart
    {K m n : ℕ} {σ D : ℝ} {g : Graph}
    (hCut : ¬t4RootedBoundedSizeBad K σ n g) (hk : m+3≤K)
    (hn : 0<(n:ℝ)) (hp : 0<t4CutP n) (hp1 : t4CutP n≤1)
    (hD : D=(n:ℝ)*(t4CutP n)^2) (hD1 : 1≤D)
    (u x : Fin n) (hux : u≠x) (hSeed : edge u.val x.val∈g.toFinset)
    (ts : List (ℕ×ℕ×ℕ)) (hLen : ts.length=m+1)
    (hDag : degreeDagTriples ({u.val,x.val}:Finset ℕ) ts)
    (hBound : ∀ v∈ts.map Prod.fst,v<n)
    (hPos : ∀ v∈ts,edge v.1 v.2.1∈g.toFinset ∧ edge v.1 v.2.2∈g.toFinset)
    (z y : ℕ) (hz : z∈ts.map Prod.fst)
    (hy : y∈([u.val,x.val]++ts.map Prod.fst)) (hzy : z≠y)
    (hExtra : edge z y∈g.toFinset)
    (hNo : ∀ v∈ts,¬(z∈({v.1,v.2.1,v.2.2}:Finset ℕ)∧y∈({v.1,v.2.1,v.2.2}:Finset ℕ))) :
    ∃ (P : DegreeRolePlan (m+3) (m+1)) (f : Fin (m+3)→Fin n) (a : Fin (m+3)×Fin (m+3)),
      degreeShortLegalPlan m P ∧ f (degreeShortSeed m)=x ∧ degreeEdgeLabels f a={z,y} ∧
      f∈degreePositiveChartEmbeddings {degreeShortRoot m} (degreeInternalShortPins u)
        (insert a (degreeShortBaseEdges P)) g ∧
      (∀ i,(f (P i).1).val=(ts.get (Fin.cast hLen.symm i)).1 ∧
        (f (P i).2.1).val=(ts.get (Fin.cast hLen.symm i)).2.1 ∧
        (f (P i).2.2).val=(ts.get (Fin.cast hLen.symm i)).2.2) ∧
      t4RootedTemplateCount {degreeShortRoot m} (degreeInternalShortPins u)
        (insert a (degreeShortBaseEdges P)) g < (n:ℝ)^σ*D^(m+2) := by
  classical
  let roots := [u.val,x.val]
  let labs := roots++ts.map Prod.fst
  let Ur := ({u.val,x.val}:Finset ℕ)
  have hLab : ∀ v∈labs,v<n := by
    intro v hv
    rcases List.mem_append.mp hv with hR|hV
    · rcases (show v=u.val ∨ v=x.val from by simpa [roots] using hR) with rfl|rfl
      · exact u.2
      · exact x.2
    · exact hBound v hV
  have hk' : labs.length=m+3 := by simp [labs,roots,hLen]
  have huX : u.val≠x.val := fun h=>hux (Fin.ext h)
  obtain ⟨P,f,hI,hLabel,hP,hParent,hE⟩:=degree_dag_code_resize g Ur roots
    (by simp [roots,Ur]) (by simp [roots,huX]) ts hDag hPos n hLab hk' hLen
  have hLegal : degreeShortLegalPlan m P := hP
  have h0 : f (degreeShortRoot m)=u := Fin.ext (hLabel _)
  have h1 : f (degreeShortSeed m)=x := Fin.ext (hLabel _)
  obtain ⟨iz,hiz,hZv⟩:=List.getElem_of_mem (List.mem_append_right roots hz)
  obtain ⟨iy,hiy,hYv⟩:=List.getElem_of_mem hy
  have hIz : iz<labs.length := hiz
  have hIy : iy<labs.length := hiy
  let Z : Fin (m+3) := ⟨iz,hk' ▸ hIz⟩
  let Y : Fin (m+3) := ⟨iy,hk' ▸ hIy⟩
  have hZ : (f Z).val=z := (hLabel Z).trans hZv
  have hY : (f Y).val=y := (hLabel Y).trans hYv
  let a := degreeRoleNormalize Z Y
  have hA : degreeEdgeLabels f a={z,y} := by unfold a; rw [degree_normalize_preserves_labels,hZ,hY]
  have ha : a.1<a.2 := by
    have hNe : Z≠Y := fun h=>hzy (hZ.symm.trans (h ▸ hY))
    rcases lt_or_gt_of_ne hNe with h|h
    · simpa [a,degreeRoleNormalize,min_eq_left h.le,max_eq_right h.le]
    · simpa [a,degreeRoleNormalize,min_eq_right h.le,max_eq_left h.le]
  have hNE : a∉degreeShortBaseEdges P := by
    intro hA'
    rcases mem_insert.mp hA' with hh|hh
    · have hZu : z∈Ur := by
        have hb : z∈degreeEdgeLabels f a := by rw [hA]; simp
        rw [hh] at hb
        simpa [degreeEdgeLabels,h0,h1,Ur] using hb
      exact (degree_fresh_labels Ur _ (degree_dag_fresh Ur ts hDag)).2 z hz hZu
    · obtain ⟨j,h⟩:=degree_role_labels_in_own_face P f hh
      rw [hA,(hParent j).1,(hParent j).2.1,(hParent j).2.2] at h
      exact hNo _ (List.get_mem _ _) ⟨h (by simp),h (by simp)⟩
  refine ⟨P,f,a,hLegal,h1,hA,?_,hParent,?_⟩
  · apply degree_keep_subset_as_embedding g _ _ _ _ hI
    · intro i hi
      rw [mem_singleton.mp hi]
      exact h0
    · intro e he
      rcases mem_insert.mp he with rfl|he
      · dsimp only [a]
        simpa only [degree_role_normalize_resource,hZ,hY] using hExtra
      · rcases mem_insert.mp he with rfl|he
        · simpa only [h0,h1] using hSeed
        · exact hE e he
  · have hP1 := fun i=>(hP i).2.1
    have hP2 := fun i=>(hP i).2.2.1
    have hI' : Function.Injective (fun i=>(P i).1) := by
      intro i j he
      have h := congrArg Fin.val he
      change (P i).1.val=(P j).1.val at h
      rw [(hP i).1,(hP j).1] at h
      apply Fin.ext
      omega
    have hOrd (e) (he : e∈degreeShortBaseEdges P) : e.1<e.2 := by
      rcases mem_insert.mp he with rfl|he
      · change 0 < (1:ℕ)
        decide
      · exact degree_role_edges_orientation P hP1 hP2 e he
    have hSeedN : (degreeShortRoot m,degreeShortSeed m)∉degreeRoleEdges P :=
      fun he=>degree_short_seed_not_birth P (fun i=>(hP i).1) hP1 hP2 he rfl
    have hEFull : (degreeShortBaseEdges P).card=2*(m+1)+1 := by
      rw [degreeShortBaseEdges,card_insert_of_notMem hSeedN,
        degree_role_edge_count_exact P hI' hP1 hP2 (fun i=>(hP i).2.2.2)]
    have hFree : (univ \ ({degreeShortRoot m}:Finset (Fin (m+3)))).card=m+1+1 := by
      rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,card_singleton]
      omega
    simpa only [Nat.add_assoc] using degree_short_internal_cut_count hCut hk hn hp hp1 hD hD1
      (degreeShortRoot m) (fun v=>Fin.zero_le v) (degreeShortBaseEdges P) hOrd
      (degree_short_base_indegree P (fun i=>(hP i).1) hP1 hP2) a ha hNE hEFull hFree
      (degreeInternalShortPins u)

#print axioms degree_short_first_extra_cut_chart
end
end JSP960.TerminalDegreeAdaptive
