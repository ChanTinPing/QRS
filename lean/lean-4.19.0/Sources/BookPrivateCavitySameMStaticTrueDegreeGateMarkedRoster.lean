module

public import BookPrivateCavitySameMStaticTrueDegreeGateRelay
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open scoped Classical
noncomputable section
variable {ι : Type*}

theorem degree_gate_one_mark_perm (A : List ι) (m : ι×List ι)
    (hm : m∈degreeGateOneMarks A) :
    (m.1::m.2).Perm A := by
  induction A generalizing m with
  | nil => simp [degreeGateOneMarks] at hm
  | cons x A ih =>
    simp only [degreeGateOneMarks,List.mem_cons,List.mem_map] at hm
    rcases hm with h|⟨y,hy,hEq⟩
    · rw [h]
    · rw [←hEq]
      exact (List.Perm.swap x y.1 y.2).trans ((ih y hy).cons x)

theorem degree_gate_two_mark_perm (A : List ι) (m : ι×ι×List ι)
    (hm : m∈degreeGateTwoMarks A) :
    (m.1::m.2.1::m.2.2).Perm A := by
  induction A generalizing m with
  | nil => simp [degreeGateTwoMarks] at hm
  | cons x A ih =>
    simp only [degreeGateTwoMarks,List.mem_append,List.mem_map] at hm
    rcases hm with ⟨y,hy,hEq⟩|⟨y,hy,hEq⟩
    · rw [←hEq]
      exact (degree_gate_one_mark_perm A y hy).cons x
    · rw [←hEq]
      have h1 : (y.1::y.2.1::x::y.2.2).Perm (y.1::x::y.2.1::y.2.2) :=
        (List.Perm.swap x y.2.1 y.2.2).cons y.1
      have h2 : (y.1::x::y.2.1::y.2.2).Perm (x::y.1::y.2.1::y.2.2) :=
        List.Perm.swap x y.1 (y.2.1::y.2.2)
      exact h1.trans (h2.trans ((ih y hy).cons x))

theorem degree_gate_two_mark_disjoint (A : List ι) (hA : A.Nodup)
    (m : ι×ι×List ι) (hm : m∈degreeGateTwoMarks A) :
    m.1≠m.2.1 ∧ m.1∉m.2.2 ∧ m.2.1∉m.2.2 ∧ m.2.2.Nodup := by
  have h := (degree_gate_two_mark_perm A m hm).nodup_iff.mpr hA
  simpa only [List.nodup_cons,List.mem_cons,not_or,and_assoc] using h

theorem degree_gate_one_mark_length (A : List ι) : (degreeGateOneMarks A).length=A.length := by
  induction A with
  | nil => rfl
  | cons x A ih => simp [degreeGateOneMarks,ih]

theorem degree_gate_two_mark_length (A : List ι) :
    (degreeGateTwoMarks A).length=A.length.choose 2 := by
  induction A with
  | nil => rfl
  | cons x A ih =>
    simp only [degreeGateTwoMarks,List.length_append,List.length_map,ih,degree_gate_one_mark_length,List.length_cons]
    rw [show (2:ℕ)=1+1 by rfl,Nat.choose_succ_succ,Nat.choose_one_right]
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
