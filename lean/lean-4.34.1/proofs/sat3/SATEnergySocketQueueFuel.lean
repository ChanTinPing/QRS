module

public import SATEnergyActualSocketQueue
@[expose] public section

/-!
# Deterministic budget for the actual socket reader

A queued port with d generations still available has weight
(D+1)^(d+1). A fresh step removes this weight and adds at most D
children of one lower generation. The actual stopping time is
therefore bounded independently of the factory multiplicity.
-/
noncomputable section
open scoped Classical
open Finset Response.ER Response.SATGraph
namespace Response.SATModel.EnergyBridge.SocketQueue

variable {S V : Type}

def queuePotential (D : ℕ) (q : SocketQueue S V) : ℕ :=
  (q.todo.map (fun e => (D+1)^(e.2+1))).sum

theorem queuePotential_pos (D : ℕ) {q : SocketQueue S V} (h : q.todo≠[]) :
    0<queuePotential D q := by
  unfold queuePotential
  cases he : q.todo with
  | nil => exact (h he).elim
  | cons a b =>
    simp only [List.map_cons,List.sum_cons]
    exact Nat.add_pos_left (by positivity) _

theorem queuePotential_eq_zero_iff (D : ℕ) (q : SocketQueue S V) :
    queuePotential D q=0 ↔ q.todo=[] := by
  constructor
  · intro h
    by_contra hh
    exact (queuePotential_pos D hh).ne' h
  · intro h
    simp [queuePotential,h]

theorem sum_const_names (l : List S) (n : ℕ) : (l.map (fun _ => n)).sum=l.length*n := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.map_cons,List.sum_cons,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

variable (owner : S → V) (ports : V → List S)

theorem childPotential_le (D : ℕ) (hD : ∀ v,(ports v).length≤D) (y : S) (d : ℕ) :
    ((children owner ports y d).map (fun e => (D+1)^(e.2+1))).sum ≤ D*(D+1)^d := by
  by_cases h : d=0
  · simp [children,h]
  · unfold children
    rw [ite_eq_right h,List.map_map]
    have he : (fun s : S => (D+1)^(((s,d-1) : S × ℕ).2+1)) =
        fun _ => (D+1)^d := by
      funext s
      change (D+1)^(d-1+1)=(D+1)^d
      congr 1
      omega
    change ((((ports (owner y)).filter (fun p => decide (p≠y))).map
      (fun s : S => (D+1)^(((s,d-1) : S × ℕ).2+1)))).sum≤_
    rw [he,sum_const_names]
    exact Nat.mul_le_mul_right _ ((List.length_filter_le _ _).trans (hD _))

theorem stepQueue_fuel (D : ℕ) (hD : ∀ v,(ports v).length≤D)
    (q : SocketQueue S V) (e : S × S) (h : q.todo≠[]) :
    queuePotential D (stepQueue owner ports q e)<queuePotential D q := by
  rcases q with ⟨todo,seen⟩
  rcases todo with _|⟨⟨x,d⟩,tail⟩
  · exact (h rfl).elim
  · unfold stepQueue
    simp only
    split_ifs with hStop
    · exact queuePotential_pos D h
    · change ((tail ++ children owner ports e.2 d).map (fun z => (D+1)^(z.2+1))).sum <
        ((D+1)^(d+1)+(tail.map (fun z => (D+1)^(z.2+1))).sum)
      rw [List.map_append,List.sum_append,Nat.add_comm ((tail.map _).sum),pow_succ]
      have hd : 0<(D+1)^d := by positivity
      have hb : D*(D+1)^d < (D+1)^d*(D+1) := by
        rw [mul_comm ((D+1)^d) (D+1)]
        exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self D) hd
      exact Nat.add_lt_add_right ((childPotential_le owner ports D hD e.2 d).trans_lt hb) _

variable {A : Type} {rev : A → A} {col : S → A}

theorem actualQueue_drains (D : ℕ) (hD : ∀ v,(ports v).length≤D)
    (start : SocketQueue S V) (dummy : S) (P : Pairing rev col) :
    (physicalQueue owner ports start
      (mateTrace P (scheduledSource owner ports start dummy) (queuePotential D start))).todo=[] := by
  let next := scheduledSource owner ports start dummy
  let C (n : ℕ) := physicalQueue owner ports start (mateTrace P next n)
  have he (n : ℕ) :
      C (n+1) = stepQueue owner ports (C n) (next (mateTrace P next n),P.mate (next (mateTrace P next n))) := by
    unfold C physicalQueue
    rw [mateTrace,List.foldl_append,List.foldl_cons,List.foldl_nil]
  have h (n : ℕ) : queuePotential D (C n) ≤ queuePotential D start-n := by
    induction n with
    | zero => simp [C,physicalQueue,mateTrace]
    | succ n ih =>
      rw [he]
      by_cases hn : (C n).todo=[]
      · unfold stepQueue
        rw [hn]
        exact Nat.zero_le _
      · have hh := stepQueue_fuel owner ports D hD (C n)
          (next (mateTrace P next n),P.mate (next (mateTrace P next n))) hn
        omega
  exact (queuePotential_eq_zero_iff D _).mp (Nat.le_zero.mp (Nat.sub_self _ ▸ h (queuePotential D start)))

#print axioms stepQueue_fuel
#print axioms actualQueue_drains
end Response.SATModel.EnergyBridge.SocketQueue
