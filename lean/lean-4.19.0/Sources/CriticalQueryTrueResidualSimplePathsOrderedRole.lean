module

public import CriticalQueryTrueResidualSimplePathsRoleEdges
public import TerminalDegreeDAGRoleCode
@[expose] public section
namespace JSP960.TerminalDegreeAdaptive
open Finset TerminalInvariants RemovalProcess BookJointSurvival
open scoped Classical
noncomputable section

theorem path_dag_ordered_code (g : Graph) (z x u v : ℕ)
    (hN : ([z,x,u,v] : List ℕ).Nodup)
    (hSeed : edge z u∈g.toFinset ∧ edge u v∈g.toFinset ∧ edge x v∈g.toFinset)
    (ts : List (ℕ×ℕ×ℕ)) (hDag : degreeDagTriples ({z,x,u,v}:Finset ℕ) ts)
    (hPos : ∀ t∈ts,edge t.1 t.2.1∈g.toFinset ∧ edge t.1 t.2.2∈g.toFinset)
    (hAnch : ∀ t∈ts,¬(t.2.1∈({z,x}:Finset ℕ) ∧ t.2.2∈({z,x}:Finset ℕ)))
    (n : ℕ) (hBound : ∀ w∈[z,x,u,v]++ts.map Prod.fst,w<n) :
    ∃ (A B : Fin ts.length→Fin (ts.length+4)) (f : Fin (ts.length+4)→Fin n),
      Function.Injective f ∧
      (∀ i,(f i).val=([z,x,u,v]++ts.map Prod.fst).get
        (Fin.cast (by simp) i)) ∧
      (∀ j,A j<pathRoleChild ts.length j ∧ B j<pathRoleChild ts.length j ∧ A j≠B j ∧
        ¬((A j).val<2 ∧ (B j).val<2)) ∧
      (∀ e∈pathRoleEdges ts.length A B,edge (f e.1).val (f e.2).val∈g.toFinset) ∧
      (∀ j,(f (pathRoleChild ts.length j)).val=(ts.get j).1 ∧
        (f (A j)).val=(ts.get j).2.1 ∧ (f (B j)).val=(ts.get j).2.2) := by
  let roots : List ℕ := [z,x,u,v]
  let Ls := roots++ts.map Prod.fst
  obtain ⟨P,gf,hi,hg,hC,hT,_⟩:=degree_dag_ordered_code g {z,x,u,v} roots (by simp [roots])
    hN ts hDag hPos n hBound
  let cast := fun i : Fin (ts.length+4)=>Fin.cast (show ts.length+4=Ls.length by simp [Ls,roots]) i
  let uncast := fun i : Fin Ls.length=>Fin.cast (show Ls.length=ts.length+4 by simp [Ls,roots]) i
  let f := fun i=>gf (cast i)
  let A := fun j=>uncast (P j).2.1
  let B := fun j=>uncast (P j).2.2
  have hF (i : Fin (ts.length+4)) : (f i).val=Ls.get (cast i) := hg (cast i)
  have hfInj : Function.Injective f := fun i j he=>Fin.ext (show (cast i).val=(cast j).val from congrArg Fin.val (hi he))
  have hChild (j : Fin ts.length) : cast (pathRoleChild ts.length j)=(P j).1 := by
    apply Fin.ext
    simpa [cast,pathRoleChild,roots,Nat.add_comm] using (hC j).1.symm
  have hRow (j : Fin ts.length) : (f (pathRoleChild ts.length j)).val=(ts.get j).1 ∧
      (f (A j)).val=(ts.get j).2.1 ∧ (f (B j)).val=(ts.get j).2.2 := by
    change (gf (cast (pathRoleChild ts.length j))).val=(ts.get j).1 ∧ _ ∧ _
    rw [hChild]
    exact hT j
  have hAnchor (i : Fin (ts.length+4)) (h : i.val<2) : (f i).val∈({z,x}:Finset ℕ) := by
    rw [hF]
    by_cases he : i.val=0
    · have hcast : cast i=⟨0,by simp [Ls,roots]⟩ := Fin.ext he
      rw [hcast]
      simp [Ls,roots]
    · have he1 : i.val=1 := by omega
      have hcast : cast i=⟨1,by simp [Ls,roots]⟩ := Fin.ext he1
      rw [hcast]
      simp [Ls,roots]
  refine ⟨A,B,f,hfInj,hF,?_,?_,hRow⟩
  · intro j
    obtain ⟨hidx,ha,hb,hNe⟩:=hC j
    refine ⟨?_,?_,?_,?_⟩
    · simpa [A,uncast,pathRoleChild,Fin.lt_def,roots,hidx,Nat.add_comm] using ha
    · simpa [B,uncast,pathRoleChild,Fin.lt_def,roots,hidx,Nat.add_comm] using hb
    · exact fun H=>hNe (Fin.ext (show (A j).val=(B j).val from congrArg Fin.val H))
    · intro H
      have ht := hRow j
      exact hAnch _ (List.get_mem ts j) ⟨ht.2.1 ▸ hAnchor (A j) H.1,ht.2.2 ▸ hAnchor (B j) H.2⟩
  · intro e he
    rcases mem_union.mp he with hs|hs
    · simp only [pathRoleSeed,mem_insert,mem_singleton] at hs
      rcases hs with rfl|rfl|rfl <;> simp [hF,Ls,roots,cast,hSeed]
    · obtain ⟨j,_,hj⟩:=mem_biUnion.mp hs
      simp only [pathRoleBirthPair,mem_insert,mem_singleton] at hj
      obtain ⟨h1,h2,h3⟩:=hRow j
      rcases hj with rfl|rfl
      · simpa only [h1,h2,edge_comm] using (hPos _ (List.get_mem ts j)).1
      · simpa only [h1,h3,edge_comm] using (hPos _ (List.get_mem ts j)).2

end
end JSP960.TerminalDegreeAdaptive

