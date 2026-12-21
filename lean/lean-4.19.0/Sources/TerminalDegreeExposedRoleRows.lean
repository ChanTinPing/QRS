module

public import TerminalDegreeExactRoleEdgeCounts
public import TerminalDegreeRootedScalePayoff
@[expose] public section

/-! The tested rooted shape omits root-internal edges. Its actual induced
exposed-resource count is the exact sum of the two retained parent
indicators for every considered child. -/
namespace JSP960.TerminalDegreeAdaptive
open Finset JSP960.RemovalTerminalLaw JSP960.BookJointSurvival.Timeline
noncomputable section

def degreeRoleTestEdges {k m : ℕ} (P : DegreeRolePlan k m) (R : Finset (Fin k)) :
    Finset (Fin k×Fin k) :=
  (degreeRoleEdges P).filter (fun e=>¬(e.1∈R ∧ e.2∈R))

def degreeRoleExposedCharge {k : ℕ} (R F : Finset (Fin k)) (p c : Fin k) : ℕ :=
  if c∈R∪F ∧ p∈R∪F ∧ ¬(p∈R ∧ c∈R) then 1 else 0

theorem degree_role_row_retained_count {k m : ℕ} (P : DegreeRolePlan k m) (i : Fin m)
    (hp : (P i).2.1<(P i).1) (hq : (P i).2.2<(P i).1) (hD : (P i).2.1≠(P i).2.2)
    (R F : Finset (Fin k)) :
    ((degreeRoleRow P i).filter (fun e=>e.1∈R∪F ∧ e.2∈R∪F ∧ ¬(e.1∈R ∧ e.2∈R))).card=
      degreeRoleExposedCharge R F (P i).2.1 (P i).1+
      degreeRoleExposedCharge R F (P i).2.2 (P i).1 := by
  classical
  let p := (P i).2.1
  let q := (P i).2.2
  let c := (P i).1
  have hpN : degreeRoleNormalize c p=(p,c) := by
    simp [degreeRoleNormalize,p,c,min_eq_right hp.le,max_eq_left hp.le]
  have hqN : degreeRoleNormalize c q=(q,c) := by
    simp [degreeRoleNormalize,q,c,min_eq_right hq.le,max_eq_left hq.le]
  have hd : (p,c)≠(q,c) := fun h=>hD (Prod.mk.inj h).1
  unfold degreeRoleRow degreeRoleExposedCharge
  change #(({degreeRoleNormalize c p,degreeRoleNormalize c q}:Finset (Fin k×Fin k)).filter _)=_
  rw [hpN,hqN]
  let K := fun e : Fin k×Fin k=>e.1∈R∪F ∧ e.2∈R∪F ∧ ¬(e.1∈R ∧ e.2∈R)
  change #(({(p,c),(q,c)}:Finset (Fin k×Fin k)).filter K) =
    (if c∈R∪F ∧ p∈R∪F ∧ ¬(p∈R ∧ c∈R) then 1 else 0)+
    (if c∈R∪F ∧ q∈R∪F ∧ ¬(q∈R ∧ c∈R) then 1 else 0)
  have hpK : K (p,c) ↔ c∈R∪F ∧ p∈R∪F ∧ ¬(p∈R ∧ c∈R) := by
    unfold K
    tauto
  have hqK : K (q,c) ↔ c∈R∪F ∧ q∈R∪F ∧ ¬(q∈R ∧ c∈R) := by
    unfold K
    tauto
  simp only [←hpK,←hqK]
  by_cases hpc : K (p,c) <;> by_cases hqc : K (q,c) <;>
    simp [Finset.filter_insert,Finset.filter_singleton,hpc,hqc,hd]

theorem degree_role_exposed_charge_sum {k m : ℕ} (P : DegreeRolePlan k m)
    (hChild : Function.Injective (fun i=>(P i).1))
    (hp : ∀ i,(P i).2.1<(P i).1) (hq : ∀ i,(P i).2.2<(P i).1)
    (hD : ∀ i,(P i).2.1≠(P i).2.2) (R F : Finset (Fin k)) :
    (exposedTestEdges (degreeRoleTestEdges P R) R F).card =
      ∑ i,(degreeRoleExposedCharge R F (P i).2.1 (P i).1+
        degreeRoleExposedCharge R F (P i).2.2 (P i).1) := by
  classical
  let h := fun e : Fin k×Fin k=>e.1∈R∪F ∧ e.2∈R∪F ∧ ¬(e.1∈R ∧ e.2∈R)
  have hE : exposedTestEdges (degreeRoleTestEdges P R) R F=(degreeRoleEdges P).filter h := by
    ext e
    simp only [exposedTestEdges,degreeRoleTestEdges,mem_filter,h]
    tauto
  rw [hE,degree_role_filtered_edge_count P hChild hp hq h]
  apply sum_congr rfl
  intro i _
  exact degree_role_row_retained_count P i (hp i) (hq i) (hD i) R F

#print axioms degree_role_exposed_charge_sum
end
end JSP960.TerminalDegreeAdaptive
