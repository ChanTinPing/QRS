module

public import CriticalQueryActualLateFixedRawPathTV
public import CriticalQueryActualLateCountWidthTail
@[expose] public section

namespace JSP960.CriticalQuery.Predictable
open Finset FixedSample Poissonization
noncomputable section
variable {C X : Type*} [Fintype X]

omit [Fintype X] in
def frozenMarkPathCharge (B : List (C×X)→C→ℝ) :
    (n : ℕ)→List (C×X)→Path C n→Path X n→ℝ
  | 0,_,_,_ => 0
  | n+1,h,c,w => B h c.1+frozenMarkPathCharge B n ((c.1,w.1)::h) c.2 w.2

theorem fixed_count_mark_debt_is_true_path_mean
    (M : List (C×X)→C→FiniteLaw X) (B : List (C×X)→C→ℝ)
    (n : ℕ) (h : List (C×X)) (c : Path C n) :
    fixedCountExpectedMarkDebt M B n h c=
      pathMean (fixedCountExplicitUpdates M n h c) (frozenMarkPathCharge B n h c) := by
  induction n generalizing h with
  | zero => simp [fixedCountExpectedMarkDebt,fixedCountExplicitUpdates,frozenMarkPathCharge,pathMean]
  | succ n ih =>
    change B h c.1+pathMean (M h c.1) (fun x=>fixedCountExpectedMarkDebt M B n ((c.1,x)::h) c.2)=
      pathMean (join (M h c.1) (fun x=>fixedCountExplicitUpdates M n ((c.1,x)::h) c.2))
        (fun z=>B h c.1+frozenMarkPathCharge B n ((c.1,z.1)::h) c.2 z.2)
    rw [pathMean_join_exact]
    simp_rw [ih]
    unfold pathMean
    simp only [mul_add,sum_add_distrib,←sum_mul,FiniteLaw.total,one_mul]

omit [Fintype X] in
def frozenPathAt : (n : ℕ)→Path C n→Fin n→C
  | 0,_,i=>Fin.elim0 i
  | n+1,c,i=>Fin.cases c.1 (frozenPathAt n c.2) i

omit [Fintype X] in
theorem frozen_mark_path_charge_is_row_sum
    (B : List (C×X)→C→ℝ) (n : ℕ) (h : List (C×X)) (c : Path C n) (w : Path X n) :
    frozenMarkPathCharge B n h c w=
    ∑ i : Fin n,
      B (finalHistory i.val h (takeTape n i.val i.isLt.le (zipCountLabels n c w))) (frozenPathAt n c i) := by
  induction n generalizing h with
  | zero => simp [frozenMarkPathCharge]
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    change B h c.1+frozenMarkPathCharge B n ((c.1,w.1)::h) c.2 w.2=
      B h c.1+∑ i : Fin n,
        B (finalHistory i.val ((c.1,w.1)::h) (takeTape n i.val i.isLt.le (zipCountLabels n c.2 w.2)))
          (frozenPathAt n c.2 i)
    rw [ih]

/-- All expectations are of the same physical ordered tape; no row is
conditioned on the success of a future mark. A deterministic replay bound
for each row therefore adds as stated. -/
theorem fixed_count_mark_debt_of_expected_rows
    (M : List (C×X)→C→FiniteLaw X) (B : List (C×X)→C→ℝ)
    (n : ℕ) (h : List (C×X)) (c : Path C n) (e : Fin n→ℝ)
    (he : ∀ i : Fin n,pathMean (fixedCountExplicitUpdates M n h c)
      (fun w=>B (finalHistory i.val h (takeTape n i.val i.isLt.le (zipCountLabels n c w)))
        (frozenPathAt n c i))≤e i) :
    fixedCountExpectedMarkDebt M B n h c≤∑ i,e i := by
  rw [fixed_count_mark_debt_is_true_path_mean]
  have hf := funext (frozen_mark_path_charge_is_row_sum B n h c)
  rw [hf]
  unfold pathMean
  simp_rw [mul_sum]
  rw [sum_comm]
  exact sum_le_sum (fun i _=>he i)

#print axioms fixed_count_mark_debt_of_expected_rows
end
end JSP960.CriticalQuery.Predictable

