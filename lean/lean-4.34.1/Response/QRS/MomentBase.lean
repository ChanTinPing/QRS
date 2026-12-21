module

public import Response.ER.ProbeLaw
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Algebra.Polynomial
@[expose] public section

namespace Response.QRS
open MeasureTheory Finset Polynomial
open Response.ER (UnitInterval)

/-- Exact comparison of the ordered binary completion laws through order k.
For a binary posterior all such mixed moments are polynomials in its
single success coordinate, so the power test suffices. -/
def UnitMomentMatch (k : ℕ) (μ ν : Measure UnitInterval) : Prop :=
  ∀ r≤k,(∫ p:UnitInterval,p.val^r ∂μ)=(∫ p:UnitInterval,p.val^r ∂ν)

theorem unitMomentMatch_symm {k : ℕ} {μ ν : Measure UnitInterval} (h : UnitMomentMatch k μ ν) :
    UnitMomentMatch k ν μ := fun r hr=>(h r hr).symm

theorem unitMomentMatch_mono {k l : ℕ} {μ ν : Measure UnitInterval} (h : UnitMomentMatch k μ ν)
    (hl : l≤k) : UnitMomentMatch l μ ν := fun r hr=>h r (hr.trans hl)

private theorem unitMoment_integrable (r : ℕ) (μ : Measure UnitInterval) [IsFiniteMeasure μ] :
    Integrable (fun p : UnitInterval=>p.val^r) μ :=
  (continuous_subtypeVal.pow r).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem unitMomentMatch_eval {k : ℕ} {μ ν : Measure UnitInterval} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : UnitMomentMatch k μ ν) (f : ℝ[X]) (hf : f.natDegree≤k) :
    (∫ p:UnitInterval,f.eval p.val ∂μ)=(∫ p:UnitInterval,f.eval p.val ∂ν) := by
  simp only [f.eval_eq_sum_range]
  rw [integral_finsetSum _ (fun r _=>(unitMoment_integrable r μ).const_mul (f.coeff r)),
    integral_finsetSum _ (fun r _=>(unitMoment_integrable r ν).const_mul (f.coeff r))]
  apply Finset.sum_congr rfl
  intro r hr
  rw [integral_const_mul,integral_const_mul,h r ((Nat.le_of_lt_succ (Finset.mem_range.1 hr)).trans hf)]

theorem unitMomentMatch_pattern {k r : ℕ} {μ ν : Measure UnitInterval} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : UnitMomentMatch k μ ν) (hr : r≤k) (j : ℕ) (hj : j≤r) :
    (∫ p:UnitInterval,p.val^j*(1-p.val)^(r-j) ∂μ)=
      (∫ p:UnitInterval,p.val^j*(1-p.val)^(r-j) ∂ν) := by
  let f : ℝ[X] := X^j*(1-X)^(r-j)
  have hD : f.natDegree≤k := by
    have hA : ((X:ℝ[X])^j).natDegree≤j := by simpa only [natDegree_X,mul_one] using (natDegree_pow_le (p:=(X:ℝ[X])) (n:=j))
    have hB : (1-(X:ℝ[X])).natDegree≤1 := by
      rw [sub_eq_add_neg]
      exact (natDegree_add_le (1:ℝ[X]) (-X)).trans (by simp)
    have hC : ((1-(X:ℝ[X]))^(r-j)).natDegree≤r-j :=
      (natDegree_pow_le : ((1-(X:ℝ[X]))^(r-j)).natDegree ≤ (r-j)*(1-(X:ℝ[X])).natDegree).trans
        (by simpa only [mul_one] using Nat.mul_le_mul_left (r-j) hB)
    exact (natDegree_mul_le.trans (add_le_add hA hC)).trans (by omega)
  simpa only [f,eval_mul,eval_pow,eval_X,eval_sub,eval_one] using unitMomentMatch_eval h f hD

/-- Finite experiments can have different observation alphabets. Their
weights use the shared Probe law; this relation only sees the actual
scalar posterior attached to each signed/table address. -/
def FiniteUnitMomentMatch {X Y : Type} [Fintype X] [Fintype Y] (k : ℕ)
    (μ : Response.ER.Probe.Law X) (ν : Response.ER.Probe.Law Y) (x : X→ℝ) (y : Y→ℝ) : Prop :=
  ∀ r≤k,Response.ER.Probe.avg μ (fun i=>x i^r)=Response.ER.Probe.avg ν (fun j=>y j^r)

theorem finiteUnitMomentMatch_eval {X Y : Type} [Fintype X] [Fintype Y] {k : ℕ}
    {μ : Response.ER.Probe.Law X} {ν : Response.ER.Probe.Law Y} {x : X→ℝ} {y : Y→ℝ}
    (h : FiniteUnitMomentMatch k μ ν x y) (f : ℝ[X]) (hf : f.natDegree≤k) :
    Response.ER.Probe.avg μ (fun i=>f.eval (x i))=Response.ER.Probe.avg ν (fun j=>f.eval (y j)) := by
  have he {Z : Type} [Fintype Z] (P : Response.ER.Probe.Law Z) (z : Z→ℝ) :
      Response.ER.Probe.avg P (fun i=>f.eval (z i)) =
        ∑ r∈range (f.natDegree+1),f.coeff r*Response.ER.Probe.avg P (fun i=>z i^r) := by
    simp only [Response.ER.Probe.avg,eval_eq_sum_range,Finset.mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro r _
    apply sum_congr rfl
    intro i _
    ring
  rw [he,he]
  apply Finset.sum_congr rfl
  intro r hr
  rw [h r ((Nat.le_of_lt_succ (Finset.mem_range.1 hr)).trans hf)]

end Response.QRS
