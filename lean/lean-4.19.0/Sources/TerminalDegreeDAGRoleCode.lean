module

public import TerminalDegreeActualForkTriples
public import TerminalDegreeOrderedRootChronology
@[expose] public section

/-! Positive chart for the joined first-extra fork. This retains parent
labels, not just the word of face sets, so the nonparent extra can be
checked independently and the test edges chosen before quotienting. -/
namespace JSP960.TerminalDegreeAdaptive
open Finset JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.BookJointSurvival
noncomputable section

theorem degree_dag_indexed (U : Finset ℕ) (ts : List (ℕ×ℕ×ℕ))
    (h : degreeDagTriples U ts) :
    ∀ i : Fin ts.length,
      (ts.get i).2.1∈U∪((ts.take i.val).map Prod.fst).toFinset ∧
      (ts.get i).2.2∈U∪((ts.take i.val).map Prod.fst).toFinset ∧
      (ts.get i).2.1≠(ts.get i).2.2 := by
  classical
  induction ts generalizing U with
  | nil => exact fun i=>Fin.elim0 i
  | cons v vs ih =>
    intro i
    refine Fin.cases ?_ (fun j=>?_) i
    · exact ⟨mem_union_left _ h.1.1,mem_union_left _ h.1.2.1,h.1.2.2.2⟩
    · obtain ⟨hp,hq,hn⟩:=ih (insert v.1 U) h.2 j
      have hInc : (insert v.1 U)∪((vs.take j.val).map Prod.fst).toFinset⊆
          U∪(((v::vs).take j.succ.val).map Prod.fst).toFinset := by
        intro x hx
        simp only [Fin.val_succ,List.take_succ_cons,List.map_cons,List.toFinset_cons,
          mem_union,mem_insert] at hx ⊢
        tauto
      exact ⟨hInc hp,hInc hq,hn⟩

theorem degree_dag_fresh (U : Finset ℕ) (ts : List (ℕ×ℕ×ℕ))
    (h : degreeDagTriples U ts) : degreeFreshAlong U (ts.map Prod.fst) := by
  induction ts generalizing U with
  | nil => trivial
  | cons a as ih => exact ⟨h.1.2.2.1,ih _ h.2⟩

theorem degree_dag_ordered_code (g : Graph) (U : Finset ℕ)
    (roots : List ℕ) (hRoots : roots.toFinset=U) (hN : roots.Nodup)
    (ts : List (ℕ×ℕ×ℕ)) (h : degreeDagTriples U ts)
    (hPos : ∀ t∈ts,edge t.1 t.2.1∈g.toFinset ∧ edge t.1 t.2.2∈g.toFinset)
    (n : ℕ) (hBound : ∀ z∈roots++ts.map Prod.fst,z<n) :
    let xs := roots++ts.map Prod.fst
    ∃ (P : DegreeRolePlan xs.length ts.length) (f : Fin xs.length→Fin n),
      Function.Injective f ∧ (∀ i,(f i).val=xs.get i) ∧
      (∀ i,(P i).1.val=roots.length+i.val ∧ (P i).2.1<(P i).1 ∧
        (P i).2.2<(P i).1 ∧ (P i).2.1≠(P i).2.2) ∧
      (∀ i,(f (P i).1).val=(ts.get i).1 ∧ (f (P i).2.1).val=(ts.get i).2.1 ∧
        (f (P i).2.2).val=(ts.get i).2.2) ∧
      (∀ v∈degreeRoleEdges P,edge (f v.1).val (f v.2).val∈g.toFinset) := by
  classical
  dsimp only
  let zs := ts.map Prod.fst
  let xs := roots++zs
  let f (i : Fin xs.length) : Fin n := ⟨xs.get i,hBound _ (List.get_mem xs i)⟩
  obtain ⟨hZ,hU⟩:=degree_fresh_labels U zs (degree_dag_fresh U ts h)
  have hN' : xs.Nodup := by
    refine List.nodup_append'.mpr ⟨hN,hZ,?_⟩
    intro x hx hy
    exact hU x hy (by simpa [←hRoots] using hx)
  have hF : Function.Injective f := fun _ _ he=>
    (List.nodup_iff_injective_get.mp hN') (congrArg Fin.val he)
  let child (j : Fin ts.length) : Fin xs.length :=
    ⟨roots.length+j.val,by simp [xs,zs]⟩
  have hChild (j : Fin ts.length) : (f (child j)).val=(ts.get j).1 := by
    have hJ : j.val<zs.length := by simp [zs]
    change (roots++zs)[roots.length+j.val]'(by simp [zs])=(ts.get j).1
    calc
      _=zs[j.val] := by simpa only [Nat.add_comm] using (List.getElem_append_right' roots hJ).symm
      _=_ := by simp [zs]
  have hC (j : Fin ts.length) :
      ∃ a b : Fin xs.length, (f a).val=(ts.get j).2.1 ∧ (f b).val=(ts.get j).2.2 ∧
        a<child j ∧ b<child j ∧ a≠b := by
    have hP:=degree_dag_indexed U ts h j
    have hLt : j.val≤zs.length := by simp [zs]
    rw [List.map_take] at hP
    obtain ⟨a,ha,hA⟩:=degree_ordered_prefix_parent_role U roots zs hRoots hLt hP.1
    obtain ⟨b,hb,hB⟩:=degree_ordered_prefix_parent_role U roots zs hRoots hLt hP.2.1
    exact ⟨a,b,hA,hB,ha,hb,fun e=>hP.2.2 (hA.symm.trans (e ▸ hB))⟩
  choose a b ha hb haLt hbLt hab using hC
  let P : DegreeRolePlan xs.length ts.length := fun j=>(child j,a j,b j)
  refine ⟨P,f,hF,fun _=>rfl,fun j=>⟨rfl,haLt j,hbLt j,hab j⟩,
    fun j=>⟨hChild j,ha j,hb j⟩,?_⟩
  intro v hv
  obtain ⟨j,_,hV⟩:=mem_biUnion.mp hv
  have hA := hPos (ts.get j) (List.get_mem ts j)
  rcases (show v=degreeRoleNormalize (child j) (a j) ∨
      v=degreeRoleNormalize (child j) (b j) from by simpa [P] using hV) with rfl|rfl
  · simpa only [degree_role_normalize_resource,hChild,ha] using hA.1
  · simpa only [degree_role_normalize_resource,hChild,hb] using hA.2

#print axioms degree_dag_ordered_code
end
end JSP960.TerminalDegreeAdaptive
