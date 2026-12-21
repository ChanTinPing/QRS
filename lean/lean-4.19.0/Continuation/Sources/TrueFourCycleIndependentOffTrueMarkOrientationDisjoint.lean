module

public import TrueFourCycleIndependentOffNativeBinClockPrice
public import BookPrivateCavitySameMStaticTrueDegreeGateHostMarkOrder
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset
open scoped Classical
noncomputable section

/-- The actual derivative enumerates exactly one possible orientation
of any pair it visits. This is a fact about its literal list order,
not about the common-clock chronological order in either spine. -/
theorem off_true_two_marks_not_reverse {I : Type*} [DecidableEq I]
    (L : List I) (hL : L.Nodup) (q r : I) (A B : List I)
    (hQ : (q,r,A)∈degreeGateTwoMarks L) :
    (r,q,B)∉degreeGateTwoMarks L := by
  induction L generalizing q r A B with
  | nil => simp [degreeGateTwoMarks] at hQ
  | cons a L ih =>
    intro hR
    obtain ⟨hA,hTail⟩ := List.nodup_cons.mp hL
    rw [degreeGateTwoMarks,List.mem_append] at hQ hR
    rcases hQ with hQ|hQ <;> rcases hR with hR|hR
    · obtain ⟨⟨u,S⟩,hu,he⟩ := List.mem_map.mp hQ
      obtain ⟨⟨v,T⟩,_,he'⟩ := List.mem_map.mp hR
      obtain ⟨ha,hr⟩ := Prod.mk.inj he
      have hr' := (Prod.mk.inj hr).1
      have hRhead := (Prod.mk.inj he').1
      exact hA ((hr'.trans hRhead.symm) ▸ (degree_gate_one_marks_roster L hTail u S hu).1)
    · obtain ⟨⟨u,S⟩,_,he⟩ := List.mem_map.mp hQ
      obtain ⟨⟨v,w,T⟩,hv,he'⟩ := List.mem_map.mp hR
      have ha := (Prod.mk.inj he).1
      have hw := (Prod.mk.inj (Prod.mk.inj he').2).1
      exact hA ((hw.trans ha.symm) ▸ (degree_gate_two_marks_roster L hTail v w T hv).2.1)
    · obtain ⟨⟨u,v,S⟩,hu,he⟩ := List.mem_map.mp hQ
      obtain ⟨⟨w,T⟩,_,he'⟩ := List.mem_map.mp hR
      have hr := (Prod.mk.inj (Prod.mk.inj he).2).1
      have ha := (Prod.mk.inj he').1
      exact hA ((hr.trans ha.symm) ▸ (degree_gate_two_marks_roster L hTail u v S hu).2.1)
    · obtain ⟨⟨u,v,S⟩,hu,he⟩ := List.mem_map.mp hQ
      obtain ⟨⟨w,z,T⟩,hw,he'⟩ := List.mem_map.mp hR
      obtain ⟨rfl,ha⟩ := Prod.mk.inj he
      obtain ⟨rfl,_⟩ := Prod.mk.inj ha
      have hv := (Prod.mk.inj he').1
      have hu' := (Prod.mk.inj (Prod.mk.inj he').2).1
      change w=v at hv
      change z=u at hu'
      rw [hv,hu'] at hw
      exact ih hTail u v S T hu hw

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
