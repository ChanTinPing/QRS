module

public import ERHistoryEdgePrice
@[expose] public section

/-! The two orientations of the scalar socket have the same expected
slot cost, including the conditional prior and its actual letter. -/
noncomputable section
namespace Response.ERLower.WordKernel
open Filter MeasureTheory Finset Response.ER Response.ER.Probe Macro ReportFixed Information
open scoped Classical Topology

variable {l k : ℕ} {d : ℝ} (hd : 0 < d) (hk : 2 ≤ k) (H : History l)

variable {n : ℕ} (f : H.J → Option (Fin k) → UnitInterval → ℝ)
    (cf : ∀ i x, Continuous (f i x))

def secondCost (i : H.J) (z : Scalars) := avg (edgeLaw hk z) (fun x => f i x.2 z.2)
def firstCost (i : H.J) (z : Scalars) := avg (edgeLaw hk z) (fun x => f i x.1 z.1)

include cf in
theorem second_cont (i : H.J) : Continuous (secondCost hk H f i) :=
  continuous_finsetSum _ fun x _ => (edgeLaw_cont hk x).mul ((cf i x.2).comp continuous_snd)

theorem first_swap (i : H.J) (z : Scalars) :
    firstCost hk H f i z = secondCost hk H f i z.swap := by
  unfold firstCost secondCost avg
  rw [← Equiv.sum_comp (Equiv.prodComm _ _) (fun x : PairLetters k =>
    (edgeLaw hk z.swap).w x * f i x.2 z.swap.2)]
  apply sum_congr rfl
  intro x _
  exact congrArg (· * f i x.1 z.1) (omega_rev hk z.1 z.2 x.1 x.2)

theorem orientation :
    avg (barePair H) (fun i => ∫ z, firstCost hk H f i.1 z ∂scalarPair H i) =
      avg (barePair H) (fun i => ∫ z, secondCost hk H f i.2 z ∂scalarPair H i) := by
  unfold avg
  rw [← Equiv.sum_comp (Equiv.prodComm _ _) (fun i : H.J × H.J =>
    (barePair H).w i * ∫ z, secondCost hk H f i.2 z ∂scalarPair H i)]
  apply sum_congr rfl
  intro i _
  simp only [barePair,SATGraph.joint,Equiv.prodComm_apply,Prod.swap,first_swap,scalarPair]
  rw [mul_comm (H.ν.w i.1) (H.ν.w i.2)]
  exact congrArg (H.ν.w i.2 * H.ν.w i.1 * ·) (integral_prod_swap
    (secondCost hk H f i.1))

theorem single_slot (i : Fin (n+1) → H.J) (u : Inputs (n+1)) (b : Fin (n+1)) :
    avg (conditional hk u) (fun w => f (i b) (w b) (u b)) =
      secondCost hk H f (i b) (message hk (tail b u),u b) := by
  let p := SATGraph.push (conditional hk u) (fun w => (outgoing w b,w b))
  have eq (x : PairLetters k) : p.w x = (edgeLaw hk (message hk (tail b u),u b)).w x := by
    simpa only [p,SATGraph.push,SATGraph.mix,SATGraph.atom,Prod.mk.injEq,avg,
      Prod.ext_iff,edgeLaw] using port_exact hk u b x.1 x.2
  rw [show avg (conditional hk u) (fun w => f (i b) (w b) (u b)) =
    avg p (fun x => f (i b) x.2 (u b)) from by simp [p]]
  simp only [avg,eq,secondCost]

#print axioms orientation
#print axioms single_slot
end Response.ERLower.WordKernel
