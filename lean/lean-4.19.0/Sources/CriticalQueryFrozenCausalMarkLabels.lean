module

public import CriticalQueryCausalMaximalPaths
public import CriticalQueryOrderedCountDisintegration
@[expose] public section

/-! Auxiliary real/raw mark couplings can be inserted in the frozen
integer replay without changing the conditional fine-label law, even
when conditioning at a later fixed cut on both earlier marks and labels. -/
namespace JSP960.CriticalQuery.Predictable
open Finset FixedSample
noncomputable section
variable {C X A : Type*} [Fintype C] [Fintype X] [Fintype A]

def eraseCountMark (x : C×(X×A)) : C×X := (x.1,x.2.1)

def fixedCountCausalMarkKernel
    (M : List (C×X)→C→FiniteLaw X)
    (Add : List (C×(X×A))→C→X→FiniteLaw A)
    (h : List (C×(X×A))) (c : C) : FiniteLaw (X×A) :=
  join (M (h.map eraseCountMark) c) (Add h c)

omit [Fintype C] in
theorem fixed_count_causal_mark_expected_labels
    (M : List (C×X)→C→FiniteLaw X)
    (Add : List (C×(X×A))→C→X→FiniteLaw A)
    (n : ℕ) (h : List (C×(X×A))) (c : Path C n) (f : Path X n→ℝ) :
    pathMean (fixedCountExplicitUpdates (fixedCountCausalMarkKernel M Add) n h c)
      (fun z=>f (mapPath Prod.fst n z))=
    pathMean (fixedCountExplicitUpdates M n (h.map eraseCountMark) c) f := by
  induction n generalizing h with
  | zero =>
    change pathMean (nilLaw : FiniteLaw (Path (X×A) 0)) (fun _=>f PUnit.unit)=
      pathMean (nilLaw : FiniteLaw (Path X 0)) f
    have hf (x : Path X 0) : f x=f PUnit.unit := by cases x; rfl
    simp only [pathMean,nilLaw,one_mul,hf,sum_const,nsmul_eq_mul,card_univ,Fintype.card_unique,Nat.cast_one,one_mul]
  | succ n ih =>
    change pathMean (join (fixedCountCausalMarkKernel M Add h c.1)
       (fun z=>fixedCountExplicitUpdates (fixedCountCausalMarkKernel M Add) n ((c.1,z)::h) c.2))
         (fun z=>f (mapPath Prod.fst (n+1) z)) =
      pathMean (join (M (h.map eraseCountMark) c.1)
        (fun x=>fixedCountExplicitUpdates M n ((c.1,x)::h.map eraseCountMark) c.2))
          f
    rw [pathMean_join_exact,pathMean_join_exact]
    have hx (z : X×A) :
        pathMean (fixedCountExplicitUpdates (fixedCountCausalMarkKernel M Add) n ((c.1,z)::h) c.2)
          (fun w=>f (mapPath Prod.fst (n+1) (z,w)))=
        pathMean (fixedCountExplicitUpdates M n ((c.1,z.1)::h.map eraseCountMark) c.2)
          (fun y=>f (z.1,y)) := by
      exact ih ((c.1,z)::h) c.2 (fun y=>f (z.1,y))
    simp_rw [hx]
    rw [Fintype.sum_prod_type]
    apply sum_congr rfl
    intro x _
    change (∑ a,(M (h.map eraseCountMark) c.1).mass x*(Add h c.1 x).mass a*
          pathMean (fixedCountExplicitUpdates M n ((c.1,x)::h.map eraseCountMark) c.2) (fun y=>f (x,y)))=_
    simp only [mul_assoc,←mul_sum,←sum_mul,(Add h c.1 x).total,one_mul]

omit [Fintype C] in
theorem fixed_count_causal_mark_labels [DecidableEq X]
    (M : List (C×X)→C→FiniteLaw X)
    (Add : List (C×(X×A))→C→X→FiniteLaw A)
    (n : ℕ) (h : List (C×(X×A))) (c : Path C n) :
    mapLaw (fixedCountExplicitUpdates (fixedCountCausalMarkKernel M Add) n h c)
      (mapPath Prod.fst n)=fixedCountExplicitUpdates M n (h.map eraseCountMark) c := by
  apply finite_law_eq_of_path_means
  intro f
  rw [pathMean_mapLaw]
  exact fixed_count_causal_mark_expected_labels M Add n h c f

def fixedCountMaximalRawAttachment [DecidableEq A]
    (M : List (C×X)→C→FiniteLaw X)
    (gen : List (C×X)→C→X→A)
    (raw : List (C×X)→C→FiniteLaw A) (a0 : A)
    (h : List (C×(X×A))) (c : C) (x : X) : FiniteLaw A :=
  attachRawMark (M (h.map eraseCountMark) c) (gen (h.map eraseCountMark) c)
    (raw (h.map eraseCountMark) c) a0 x

omit [Fintype C] in
theorem fixed_count_step_raw_mark_marginal [DecidableEq A]
    (M : List (C×X)→C→FiniteLaw X)
    (gen : List (C×X)→C→X→A)
    (raw : List (C×X)→C→FiniteLaw A) (a0 : A)
    (h : List (C×(X×A))) (c : C) :
    mapLaw (fixedCountCausalMarkKernel M (fixedCountMaximalRawAttachment M gen raw a0) h c) Prod.snd =
      raw (h.map eraseCountMark) c :=
  attached_raw_mark_marginal (M (h.map eraseCountMark) c) (gen (h.map eraseCountMark) c)
    (raw (h.map eraseCountMark) c) a0

#print axioms fixed_count_causal_mark_labels
#print axioms fixed_count_step_raw_mark_marginal
end
end JSP960.CriticalQuery.Predictable
