module

public import BookPrivateCavitySameMStaticTrueDegreeGateMarkRosterUsed
public import BookPrivateCavitySameMStaticTrueDegreeGateRawPhysicalTail
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset
open scoped Classical
noncomputable section

variable {I : Type*} [DecidableEq I]

omit [DecidableEq I] in
theorem degree_gate_one_marks_fst (A : List I) :
    (degreeGateOneMarks A).map Prod.fst=A := by
  induction A with
  | nil => rfl
  | cons t A ih =>
    simp only [degreeGateOneMarks,List.map_cons,List.map_map,Function.comp_def]
    exact congrArg (List.cons t) ih

theorem degree_gate_two_marks_pairs_nodup (A : List I) (hA : A.Nodup) :
    ((degreeGateTwoMarks A).map fun z=>(z.1,z.2.1)).Nodup := by
  induction A with
  | nil => simp [degreeGateTwoMarks]
  | cons t A ih =>
    obtain ⟨ht,hN⟩ := List.nodup_cons.mp hA
    simp only [degreeGateTwoMarks,List.map_append,List.map_map,Function.comp_def]
    apply List.nodup_append.mpr
    refine ⟨?_,ih hN,?_⟩
    · have hEq : (degreeGateOneMarks A).map (fun z=>(t,z.1)) = A.map (fun j=>(t,j)) := by
        calc
          _ = ((degreeGateOneMarks A).map Prod.fst).map (fun j : I => (t,j)) := by
            rw [List.map_map]
            rfl
          _ = _ := congrArg (List.map (fun j : I => (t,j))) (degree_gate_one_marks_fst A)
      rw [hEq]
      exact hN.map (fun _ _ h=>congrArg Prod.snd h)
    · intro z hz z2 hZ heq
      subst z2
      obtain ⟨⟨q,R⟩,_,rfl⟩ := List.mem_map.mp hz
      obtain ⟨⟨m,n,S⟩,hS,hEq⟩ := List.mem_map.mp hZ
      have hm : m∈A := (degree_gate_two_marks_roster A hN m n S hS).1
      have hmt : m=t := congrArg Prod.fst hEq
      exact ht (hmt ▸ hm)

theorem degree_gate_two_marks_payload_nodup (A : List I) (hA : A.Nodup) :
    (degreeGateTwoMarks A).Nodup :=
  List.Nodup.of_map (fun (z : I×I×List I) => (z.1,z.2.1)) (degree_gate_two_marks_pairs_nodup A hA)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
