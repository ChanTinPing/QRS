module

public import TerminalDegreeChartRoles
public import Mathlib.Data.List.OfFn
@[expose] public section

namespace JSP960.TerminalDegreeAdaptive
open Finset JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.BookJointSurvival
noncomputable section

abbrev DegreeRolePlan (k m : ℕ) := Fin m→(Fin k×Fin k×Fin k)

def degreeRoleDecode {k m n : ℕ} (P : DegreeRolePlan k m) (f : Fin k→Fin n) :
    List (Finset ℕ) :=
  List.ofFn (fun j=>{(f (P j).1).val,(f (P j).2.1).val,(f (P j).2.2).val})

def degreeRoleNormalize {k : ℕ} (x y : Fin k) : Fin k×Fin k :=
  (min x y,max x y)

def degreeRoleEdges {k m : ℕ} (P : DegreeRolePlan k m) : Finset (Fin k×Fin k) :=
  univ.biUnion (fun j=>{degreeRoleNormalize (P j).1 (P j).2.1,
    degreeRoleNormalize (P j).1 (P j).2.2})

theorem degree_role_normalize_resource {k n : ℕ} (f : Fin k→Fin n) (x y : Fin k) :
    edge (f (degreeRoleNormalize x y).1).val (f (degreeRoleNormalize x y).2).val =
      edge (f x).val (f y).val := by
  rcases le_total x y with hh|hh
  · simp [degreeRoleNormalize,min_eq_left hh,max_eq_right hh]
  · simp [degreeRoleNormalize,min_eq_right hh,max_eq_left hh,edge_comm]

/-- The index of every boundary vertex remains in the initial
unmodified segment of the roster, and each finite plan decodes to the
literal actual physical triangle word. -/
theorem degree_actual_chart_has_role_code (g : Graph) (U : Finset ℕ)
    (last : Option ℕ) (zs : List ℕ) (es : List Edge) (os : List Offer)
    (h : degreeParentChart g U last zs es os) (hFresh : degreeFreshAlong U zs)
    (n : ℕ) (hU : ∀ z∈U.toList++zs,z<n) :
    let labels := U.toList++zs
    ∃ (P : DegreeRolePlan labels.length zs.length) (f : Fin labels.length→Fin n),
      Function.Injective f ∧ (∀ i,(f i).val=labels.get i) ∧
        (∀ v∈degreeRoleEdges P,edge (f v.1).val (f v.2).val∈g.toFinset) ∧
        os.map faceVerts=degreeRoleDecode P f := by
  classical
  dsimp only
  let labels := U.toList++zs
  let f (i : Fin labels.length) : Fin n := ⟨labels.get i,hU _ (List.get_mem labels i)⟩
  have hInj : Function.Injective f := fun i j hh=>
    (List.nodup_iff_injective_get.mp (degree_label_roster_nodup U zs hFresh)) (congrArg Fin.val hh)
  obtain ⟨ts,hLen,hBirth,hTape,hEdges⟩:=degree_parent_chart_triples g U last zs es os h
  have hMember (x : ℕ) (hx : x∈U∪zs.toFinset) : ∃ i : Fin labels.length,(f i).val=x := by
    apply List.get_of_mem
    simpa [labels] using hx
  have hChart (j : Fin ts.length) :
      ∃ i a b : Fin labels.length, (f i).val=(ts.get j).1 ∧
        (f a).val=(ts.get j).2.1 ∧ (f b).val=(ts.get j).2.2 := by
    have ht := List.get_mem ts j
    have hZ : (ts.get j).1∈zs := by
      rw [←hBirth]
      exact List.mem_map.mpr ⟨_,ht,rfl⟩
    obtain ⟨i,hi⟩:=hMember _ (mem_union_right _ (List.mem_toFinset.mpr hZ))
    obtain ⟨a,ha⟩:=hMember _ (hEdges _ ht).1
    obtain ⟨b,hb⟩:=hMember _ (hEdges _ ht).2.1
    exact ⟨i,a,b,hi,ha,hb⟩
  choose i a b hi ha hb using hChart
  let lift : Fin zs.length→Fin ts.length := Fin.cast hLen.symm
  let P : DegreeRolePlan labels.length zs.length := fun j=>(i (lift j),a (lift j),b (lift j))
  refine ⟨P,f,hInj,fun _=>rfl,?_,?_⟩
  · intro v hv
    obtain ⟨j,_,hV⟩:=mem_biUnion.mp hv
    have hPos := (hEdges (ts.get (lift j)) (List.get_mem ts (lift j))).2.2
    rcases (show v=degreeRoleNormalize (i (lift j)) (a (lift j)) ∨
        v=degreeRoleNormalize (i (lift j)) (b (lift j)) from by simpa [P] using hV) with rfl|rfl
    · simpa only [degree_role_normalize_resource,hi,ha] using hPos.1
    · simpa only [degree_role_normalize_resource,hi,hb] using hPos.2
  · rw [hTape,degreeRoleDecode,←List.ofFn_get ts,List.map_ofFn]
    rw [List.ofFn_congr hLen]
    apply congrArg (List.ofFn : (Fin zs.length→Finset ℕ)→List (Finset ℕ))
    funext j
    change ({(ts.get (lift j)).1,(ts.get (lift j)).2.1,(ts.get (lift j)).2.2}:Finset ℕ) =
      {(f (i (lift j))).val,(f (a (lift j))).val,(f (b (lift j))).val}
    rw [hi,ha,hb]

#print axioms degree_actual_chart_has_role_code
end
end JSP960.TerminalDegreeAdaptive
