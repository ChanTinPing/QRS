module

public import SATReverseWordVariation
@[expose] public section

/-! At a clause the reverse bit can move to a child only if its
sibling sends a hit. A missed output then makes the child a zero.
The marked position is used exactly once, not resampled. -/
noncomputable section
open scoped Classical ENNReal Topology ProbabilityTheory
open MeasureTheory ProbabilityTheory InformationTheory Response.SATModel.EnergyBridge Filter Set
namespace Response.SATModel.ReverseReport

variable {d : ℕ} {Γ : SignedReports d}

def hitPayment (K : HalfReader d) (r t : ClauseHalfSnapshot d) :=
  if t.2 then ENNReal.ofReal (variableGap K (r.1 (Fin.last d))) else 0

def clauseBranch (K : HalfReader d) (i j : Fin 3) (r t : ClauseHalfSnapshot d) :=
  if j=i then 0 else
    if j.val=0 ∨ (i.val=0 ∧ j.val=1) then hitPayment K r t else hitPayment K t r

theorem clauseBranch_sum (K : HalfReader d) (i : Fin 3) (r t : ClauseHalfSnapshot d) :
    ∑ j,clauseBranch K i j r t = hitPayment K r t + hitPayment K t r := by
  rw [Fin.sum_univ_three]
  fin_cases i <;> norm_num [clauseBranch]

theorem hitPayment_bound (K : HalfReader d) (s : Bool) (r t : ClauseHalfSnapshot d)
    (hr : (r.2 && t.2)=false) :
    localTV (forwardVar K s (r.1 (Fin.last d),r.2) false)
      (forwardVar K s (r.1 (Fin.last d),r.2) t.2) ≤ hitPayment K r t := by
  unfold hitPayment
  cases ht : t.2
  · simp [localTV_refl]
  · have hf : r.2=false := by simpa [ht] using hr
    rw [hf,ite_eq_left rfl]
    exact ENNReal.ofReal_le_ofReal
      (gap_upper (fun u=>forwardVar K u (r.1 (Fin.last d),false)) s)

def clauseOut (i j : Fin 3) (parent r t : ClauseHalfSnapshot d) (s : Bool) :=
  (s,snapshotEdgeReport d (literalFront j (literalBack i (parent,r,t))))

theorem clauseOut_bound (K : HalfReader d) (i j : Fin 3) (hij : j≠i)
    (p q r t : ClauseHalfSnapshot d) (hp : p.2=false) (hq : q.2=true)
    (hr : (r.2 && t.2)=false) (s : Bool) :
    localTV (canonical K false (clauseOut i j p r t s))
      (canonical K false (clauseOut i j q r t s)) ≤ clauseBranch K i j r t := by
  have hr' : (t.2 && r.2)=false := (Bool.and_comm ..).trans hr
  fin_cases i <;> fin_cases j <;> try exact (hij rfl).elim
  all_goals
    norm_num [canonical,clauseOut,snapshotEdgeReport,edgeLastVariable,edgeLastSymbol,literalFront,literalBack,
      clauseBranch,hp,hq]
    first | exact hitPayment_bound K s r t hr | exact hitPayment_bound K s t r hr'

def clausePay (K : HalfReader d) (z : ClauseRecord) :=
  let r := clauseHalfSnapshot d z.1.1 z.2.1
  let t := clauseHalfSnapshot d z.1.2 z.2.2
  hitPayment K r t + hitPayment K t r

theorem FullReader.clause_tv (E : FullReader Γ) (K : HalfReader d)
    (p q : ClauseHalfSnapshot d) (hp : p.2=false) (hq : q.2=true)
    (x : ClauseRecord × ClauseMarkWorld) (hc : (rootWarning x.1.2.1 && rootWarning x.1.2.2)=false) :
    ENNReal.ofReal (jointEventTV
      (E.childRead (canonical K) true (clauseContinuationRead d p x))
      (E.childRead (canonical K) true (clauseContinuationRead d q x))) ≤ clausePay K x.1 := by
  let r := clauseHalfSnapshot d x.1.1.1 x.1.2.1
  let t := clauseHalfSnapshot d x.1.1.2 x.1.2.2
  let w := fun parent j=>clauseOut x.2.1 j parent r t (x.2.2 j)
  exact (E.paired_word (canonical K) true x.2.1 (w p) (w q) rfl
    (fun j=>clauseBranch K x.2.1 j r t)
    (fun j hj=>clauseOut_bound K x.2.1 j hj p q r t hp hq hc _)).trans_eq
      (clauseBranch_sum K x.2.1 r t)

#print axioms FullReader.clause_tv
end Response.SATModel.ReverseReport
