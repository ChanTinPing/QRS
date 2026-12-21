module

public import SATEnergyFixedWindowQueue
@[expose] public section

/-! Uniform finite stopping for bounded ordered windows. This bound
depends on the arity cutoff and radius, not on the macro population.
Thus no growing-transcript convergence hypothesis is needed. -/
noncomputable section
open scoped Classical ENNReal Topology
open MeasureTheory Filter
namespace Response.SATModel.EnergyBridge.WindowTrace
attribute [local instance] listSpace listSingle

variable {X : Type}

def work (B : ℕ) (l : List (Bool × X × ℕ)) : ℕ :=
  (l.map (fun x => (B+1)^x.2.2)).sum

def budget (B d : ℕ) : Queue X → ℕ
  | none => (B+1)^(d+1)
  | some l => work B l

theorem child_work (B d : ℕ) (s r : Bool) (p : AtWordPort X) (hp : p.1.1 ≤ B) :
    work B (children s d p r) < (B+1)^(d+1) := by
  let l := (List.finRange p.1.1).filter (fun i => r || decide (i ≠ p.2))
  have hl : l.length ≤ B :=
    (List.length_filter_le _ _).trans (by simpa using hp)
  have h : work B (children s d p r) = l.length * (B+1)^d := by
    change work B (l.map (fun i => (s,p.1.2 i,d))) = _
    simp only [work,List.map_map,Function.comp_def]
    simp
  rw [h,pow_succ',Nat.mul_comm (B+1) _]
  rw [Nat.mul_comm l.length]
  exact Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_of_le hl) (by positivity)

theorem decrease (B d : ℕ) (q : Queue X) (hq : q ≠ some []) (p : AtWordPort X)
    (hp : p.1.1 ≤ B) : budget B d (expand d q p) < budget B d q := by
  match q with
  | none => exact child_work B d false true p hp
  | some [] => exact (hq rfl).elim
  | some ((_,_,0)::tail) => simp [expand,budget,work]
  | some ((s,_,j+1)::tail) =>
    change work B (tail ++ children (!s) j p false) < (B+1)^(j+1) + work B tail
    have ha (a b : List (Bool × X × ℕ)) : work B (a ++ b) = work B a + work B b := by
      simp [work]
    rw [ha, Nat.add_comm]
    exact Nat.add_lt_add_right (child_work B j (!s) false p hp) _

theorem finished (B d : ℕ) (q : Queue X) (l : List (AtWordPort X))
    (hl : budget B d q ≤ l.length) (hb : ∀ p ∈ l, p.1.1 ≤ B) :
    l.foldl (expand d) q = some [] := by
  induction l generalizing q with
  | nil =>
    match q with
    | none =>
      have h : 0 < (B+1)^(d+1) := by positivity
      exact (Nat.not_le_of_lt h hl).elim
    | some [] => rfl
    | some ((_,_,j)::tail) =>
      have h : 0 < (B+1)^j + work B tail := by positivity
      exact (Nat.not_le_of_lt h hl).elim
  | cons p l ih =>
    rw [List.foldl_cons]
    refine ih _ ?_ (fun a ha => hb a (List.mem_cons_of_mem _ ha))
    by_cases hq : q = some []
    · simp [hq,expand,budget,work]
    exact Nat.le_of_lt_succ ((decrease B d q hq p (hb p List.mem_cons_self)).trans_le hl)

theorem finished_on_atoms [Countable X] (B d : ℕ) (K : Queue X → Measure (AtWordPort X))
    (cap : ∀ q p, K q {p} ≠ 0 → p.1.1 ≤ B) (q : Queue X) (k : ℕ)
    (h : budget B d q ≤ k) (l : List (AtWordPort X))
    (hl : law K (expand d) k q {l} ≠ 0) :
    l.foldl (expand d) q = some [] := by
  induction k generalizing q l with
  | zero =>
    have he : l = [] := by
      by_contra hn
      simp [law,Measure.dirac_apply',Ne.symm hn] at hl
    subst l
    exact finished B d q [] h (by simp)
  | succ k ih =>
    cases l with
    | nil => exact (hl (no_empty _ _ _ _)).elim
    | cons p l =>
      rw [mass_cons] at hl
      rw [List.foldl_cons]
      refine ih _ ?_ l (right_ne_zero_of_mul hl)
      by_cases hq : q = some []
      · simp [hq,expand,budget,work]
      exact Nat.le_of_lt_succ ((decrease B d q hq p (cap _ _ (left_ne_zero_of_mul hl))).trans_le h)

#print axioms finished_on_atoms
end Response.SATModel.EnergyBridge.WindowTrace
