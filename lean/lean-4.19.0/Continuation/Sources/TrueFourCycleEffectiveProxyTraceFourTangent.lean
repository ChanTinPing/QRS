module

public import TrueFourCycleIndependentOffSignedPathLedger
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Linarith
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset Matrix
open scoped Classical BigOperators Matrix

noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
theorem effective_proxy_trace_gram_nonneg (X : Matrix V V ℝ) :
    0≤Matrix.trace (Xᵀ*X) := by
  unfold Matrix.trace
  simp only [Matrix.diag_apply,Matrix.mul_apply,Matrix.transpose_apply]
  exact sum_nonneg fun _ _=>sum_nonneg fun _ _=>mul_self_nonneg _

/-- Exact finite tangent support for trace of the fourth power of a
symmetric matrix. The omitted terms are two actual Gram squares. -/
theorem effective_proxy_trace_four_tangent (A E : Matrix V V ℝ)
    (hA : Aᵀ=A) (hE : Eᵀ=E) :
    Matrix.trace (A^4)+4*Matrix.trace (A^3*E)≤Matrix.trace ((A+E)^4) := by
  let S := A*A
  let B := A*E+E*A+E*E
  have hBt : Bᵀ=B := by
    unfold B
    rw [Matrix.transpose_add,Matrix.transpose_add,Matrix.transpose_mul,
      Matrix.transpose_mul,Matrix.transpose_mul,hA,hE]
    abel
  have hG : 0≤Matrix.trace (B*B) := by
    simpa only [hBt] using effective_proxy_trace_gram_nonneg B
  have hCross : 0≤Matrix.trace (S*(E*E)) := by
    have H : Matrix.trace (S*(E*E))=Matrix.trace ((A*E)ᵀ*(A*E)) := by
      calc
        _ = Matrix.trace ((S*E)*E) := by rw [mul_assoc S E]
        _ = Matrix.trace (E*(S*E)) := Matrix.trace_mul_comm _ _
        _ = _ := by
          rw [Matrix.transpose_mul,hA,hE]
          congr 1
          unfold S
          noncomm_ring
    rw [H]
    exact effective_proxy_trace_gram_nonneg _
  have hSp : Matrix.trace (S*(A*E))=Matrix.trace (A^3*E) := by
    congr 1
    unfold S
    noncomm_ring
  have hSm : Matrix.trace (S*(E*A))=Matrix.trace (A^3*E) := by
    calc
      _ = Matrix.trace ((S*E)*A) := by rw [mul_assoc S E]
      _ = Matrix.trace (A*(S*E)) := Matrix.trace_mul_comm _ _
      _ = _ := by congr 1; unfold S; noncomm_ring
  have hB : Matrix.trace (S*B)=2*Matrix.trace (A^3*E)+Matrix.trace (S*(E*E)) := by
    unfold B
    rw [mul_add,mul_add,Matrix.trace_add,Matrix.trace_add,hSp,hSm]
    ring
  have hProd : (A+E)^4=(S*S+S*B)+(B*S+B*B) := by
    unfold S B
    noncomm_ring
  have hS : S*S=A^4 := by unfold S; noncomm_ring
  rw [hProd,Matrix.trace_add,Matrix.trace_add,Matrix.trace_add,
    Matrix.trace_mul_comm B S,hB,hS]
  linarith only [hG,hCross]

#print axioms effective_proxy_trace_four_tangent
end
end JSP960.TrueFourCycle
