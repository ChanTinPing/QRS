module

public import TerminalDegreeCanonicalRoleCode
public import TerminalDegreeCausalTriples
@[expose] public section

namespace JSP960.TerminalDegreeAdaptive
open Finset JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.BookJointSurvival
open scoped List
noncomputable section

theorem degree_ordered_prefix_parent_role (U : Finset ℕ) (roots zs : List ℕ)
    (hR : roots.toFinset=U) {j v : ℕ}
    (hj : j≤zs.length) (hv : v∈U∪(zs.take j).toFinset) :
    ∃ i : Fin (roots++zs).length, i.val<roots.length+j ∧ (roots++zs).get i=v := by
  classical
  have hm : v∈roots++zs.take j := by simpa [←hR] using hv
  obtain ⟨i,hi,hLabel⟩:=List.getElem_of_mem hm
  have hLen : (roots++zs.take j).length=roots.length+j := by
    simp [List.length_take,min_eq_left hj]
  have hShort : i<roots.length+j := hLen ▸ hi
  have hI : i<(roots++zs).length := by
    simp only [List.length_append]
    omega
  have hPre : roots++zs.take j <+: roots++zs := by
    refine ⟨zs.drop j,?_⟩
    rw [List.append_assoc,List.take_append_drop]
  exact ⟨⟨i,hI⟩,hLen ▸ hi,(hPre.getElem hi).symm.trans hLabel⟩

/-- A chronological role recipe has the same actual physical edges and
word, and identifies each child as its birth position (not a position
chosen after seeing the target quotient). -/
theorem degree_actual_chart_ordered_chronological_role_code
    (g : Graph) (U : Finset ℕ) (roots : List ℕ) (hR : roots.toFinset=U)
    (hRN : roots.Nodup) (last : Option ℕ)
    (zs : List ℕ) (es : List Edge) (os : List Offer)
    (h : degreeParentChart g U last zs es os) (hFresh : degreeFreshAlong U zs)
    (n : ℕ) (hU : ∀ z∈roots++zs,z<n) :
    let labels := roots++zs
    ∃ (P : DegreeRolePlan labels.length zs.length) (f : Fin labels.length→Fin n),
      Function.Injective f ∧ (∀ i,(f i).val=labels.get i) ∧
      (∀ j,(P j).1.val=roots.length+j.val ∧ (P j).2.1<(P j).1 ∧
        (P j).2.2<(P j).1 ∧ (P j).2.1≠(P j).2.2) ∧
      (∀ j,0<j.val → (P j).2.1.val=roots.length+j.val-1 ∨ (P j).2.2.val=roots.length+j.val-1) ∧
      (∀ v∈degreeRoleEdges P,edge (f v.1).val (f v.2).val∈g.toFinset) ∧
      os.map faceVerts=degreeRoleDecode P f := by
  classical
  dsimp only
  let labels := roots++zs
  let f (i : Fin labels.length) : Fin n := ⟨labels.get i,hU _ (List.get_mem labels i)⟩
  have hF := degree_label_roster_nodup U zs hFresh
  have hN : (roots++zs).Nodup := by
    rw [List.nodup_append] at hF ⊢
    refine ⟨hRN,hF.2.1,?_⟩
    intro a ha hb
    exact hF.2.2 (by simpa [←hR] using ha) hb
  have hInj : Function.Injective f := fun i j hh=>
    (List.nodup_iff_injective_get.mp hN) (congrArg Fin.val hh)
  obtain ⟨ts,hLen,hBirth,hTape,hC,hEdges⟩:=degree_parent_chart_causal_triples g U last zs es os h
  let child (j : Fin ts.length) : Fin labels.length :=
    ⟨roots.length+j.val,by have hJ:=j.2; simp [labels]; omega⟩
  have hChild (j : Fin ts.length) : (f (child j)).val=(ts.get j).1 := by
    have hJ : j.val<zs.length:=hLen ▸ j.2
    change (roots++zs)[roots.length+j.val]'(by simp; omega)=(ts.get j).1
    calc
      _=zs[j.val] := by simpa only [Nat.add_comm] using (List.getElem_append_right' roots hJ).symm
      _=_ := by simp [←hBirth]
  have hChart (j : Fin ts.length) :
      ∃ a b : Fin labels.length, (f a).val=(ts.get j).2.1 ∧ (f b).val=(ts.get j).2.2 ∧
        a<child j ∧ b<child j ∧ a≠b := by
    have hFacts := degree_causal_triples_indexed U last ts hC j
    have hJ : j.val<zs.length:=hLen ▸ j.2
    have hTake : (ts.take j.val).map Prod.fst=zs.take j.val := by
      rw [←hBirth,List.map_take]
    rw [hTake] at hFacts
    obtain ⟨a,ha,hA⟩:=degree_ordered_prefix_parent_role U roots zs hR hJ.le hFacts.1
    obtain ⟨b,hb,hB⟩:=degree_ordered_prefix_parent_role U roots zs hR hJ.le hFacts.2.1
    exact ⟨a,b,hA,hB,by simpa [child] using ha,by simpa [child] using hb,fun hEq=>hFacts.2.2 (hA.symm.trans (hEq ▸ hB))⟩
  choose a b ha hb haLt hbLt hab using hChart
  let lift : Fin zs.length→Fin ts.length := Fin.cast hLen.symm
  let P : DegreeRolePlan labels.length zs.length := fun j=>(child (lift j),a (lift j),b (lift j))
  refine ⟨P,f,hInj,fun _=>rfl,fun j=>⟨by simp [P,child,lift],haLt (lift j),hbLt (lift j),hab (lift j)⟩,?_,?_,?_⟩
  · intro j hj
    obtain ⟨k,hK,hPrev⟩:=degree_causal_triples_previous U last ts hC (lift j) hj
    have hk : k.val+1=j.val := hK
    rcases hPrev with hLc|hRc
    · left
      have hh := hInj (Fin.ext ((ha (lift j)).trans (hLc.trans (hChild k).symm)))
      have hh' := congrArg Fin.val hh
      change (a (lift j)).val=roots.length+k.val at hh'
      change (a (lift j)).val=roots.length+j.val-1
      omega
    · right
      have hh := hInj (Fin.ext ((hb (lift j)).trans (hRc.trans (hChild k).symm)))
      have hh' := congrArg Fin.val hh
      change (b (lift j)).val=roots.length+k.val at hh'
      change (b (lift j)).val=roots.length+j.val-1
      omega
  · intro v hv
    obtain ⟨j,_,hV⟩:=mem_biUnion.mp hv
    have hPos := (hEdges (ts.get (lift j)) (List.get_mem ts (lift j))).2.2
    rcases (show v=degreeRoleNormalize (child (lift j)) (a (lift j)) ∨
        v=degreeRoleNormalize (child (lift j)) (b (lift j)) from by simpa [P] using hV) with rfl|rfl
    · simpa only [degree_role_normalize_resource,hChild,ha] using hPos.1
    · simpa only [degree_role_normalize_resource,hChild,hb] using hPos.2
  · rw [hTape,degreeRoleDecode,←List.ofFn_get ts,List.map_ofFn,List.ofFn_congr hLen]
    apply congrArg (List.ofFn : (Fin zs.length→Finset ℕ)→List (Finset ℕ))
    funext j
    change ({(ts.get (lift j)).1,(ts.get (lift j)).2.1,(ts.get (lift j)).2.2}:Finset ℕ) =
      {(f (child (lift j))).val,(f (a (lift j))).val,(f (b (lift j))).val}
    rw [hChild,ha,hb]

#print axioms degree_actual_chart_ordered_chronological_role_code
end
end JSP960.TerminalDegreeAdaptive
