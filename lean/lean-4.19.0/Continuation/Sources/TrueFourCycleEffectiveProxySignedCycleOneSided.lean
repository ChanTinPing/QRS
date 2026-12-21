module

public import TrueFourCycleEffectiveProxyTraceFourTangent
public import TrueFourCycleEffectiveProxyRepeatedDiagonalAlgebra
public import TrueFourCyclePrefixSignedGradient
public import BookPrivateCavitySameMC4Walk
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset Matrix JSP960.BookPrivateCavity.SameM
open scoped Classical BigOperators Matrix
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem effective_proxy_walk4_is_trace (A : Matrix V V ℝ) :
    walk4 A=Matrix.trace (A^4) := by
  have H : A^4=A*(A*(A*A)) := by noncomm_ring
  rw [H]
  unfold walk4 cycleWeight Matrix.trace
  simp only [Matrix.diag_apply,Matrix.mul_apply,mul_sum,mul_assoc]

theorem effective_proxy_gradient_cycle_tangent_exact (A E : Matrix V V ℝ)
    (hA : ∀ i j,A i j=A j i) (hE : ∀ i j,E i j=E j i)
    (hD : ∀ i,A i i=0) :
    (∑ i,∑ j,signedGradient A i j*E i j)=
      Matrix.trace (A^3*E)-
      2*(∑ i,effectiveProxyRowSquare (A i)*(∑ j,A i j*E i j))+
      (∑ i,∑ j,(A i j)^3*E i j) := by
  let R (i : V) := effectiveProxyRowSquare (A i)
  have hR (i : V) : signedSquare A i i=R i := by
    unfold signedSquare R effectiveProxyRowSquare
    apply sum_congr rfl
    intro j _
    rw [hA j i,pow_two]
  have hCube : A^3=A*(A*A) := by noncomm_ring
  have hG (i j : V) :
      signedGradient A i j=(A^3) i j-A i j*(R i+R j-(A i j)^2) := by
    rw [signedGradient_formula A i j hD,hR,hR,hCube,hA j i,pow_two]
    rfl
  have hTrace : (∑ i,∑ j,(A^3) i j*E i j)=Matrix.trace (A^3*E) := by
    unfold Matrix.trace
    simp only [Matrix.diag_apply,Matrix.mul_apply]
    exact sum_congr rfl fun i _=>sum_congr rfl fun j _=>by rw [hE j i]
  have hReverse : (∑ i,∑ j,R j*(A i j*E i j))=(∑ i,∑ j,R i*(A i j*E i j)) := by
    calc
      _ = ∑ j,∑ i,R j*(A i j*E i j) := sum_comm
      _ = _ := sum_congr rfl fun j _=>sum_congr rfl fun i _=>by
        rw [hA i j,hE i j]
  calc
    _ = ∑ i,∑ j,((A^3) i j*E i j-R i*(A i j*E i j)-R j*(A i j*E i j)+(A i j)^3*E i j) := by
      refine sum_congr rfl fun i _=>sum_congr rfl fun j _=>?_
      rw [hG]
      ring
    _ = _ := by
      simp only [sum_add_distrib,sum_sub_distrib]
      rw [hTrace,hReverse]
      have hRow : (∑ i,∑ j,R i*(A i j*E i j)) =
          (∑ i,effectiveProxyRowSquare (A i)*(∑ j,A i j*E i j)) :=
        sum_congr rfl fun i _ => (mul_sum _ _ _).symm
      rw [hRow]
      ring

/-- Full finite one-sided C4 Taylor payment. The repository's signedC4
divides the ordered distinct walk sum by eight: the gradient coefficient
is 4 in walk units and the squared-row cost is 12R in walk units. -/
theorem effective_proxy_signed_cycle_one_sided (A E : Matrix V V ℝ)
    (hA : ∀ i j,A i j=A j i) (hE : ∀ i j,E i j=E j i)
    (hD : ∀ i,A i i=0) (hED : ∀ i,E i i=0) {R : ℝ}
    (hX : ∀ i,effectiveProxyRowSquare (A i)≤R)
    (hY : ∀ i,effectiveProxyRowSquare ((A+E) i)≤R) :
    8*signedC4 A+4*(∑ i,∑ j,signedGradient A i j*E i j)-
      12*R*(∑ i,effectiveProxyRowSquare (E i))≤8*signedC4 (A+E) := by
  have hAt : Aᵀ=A := Matrix.ext (fun _ _=>hA _ _)
  have hEt : Eᵀ=E := Matrix.ext (fun _ _=>hE _ _)
  have hTrace := effective_proxy_trace_four_tangent A E hAt hEt
  have hRepeat := effective_proxy_repeated_diagonal_upper (A : V→V→ℝ) E hX hY
  have hEntry :
      (∑ i,∑ j,(A i j)^4)+4*(∑ i,∑ j,(A i j)^3*E i j)≤
        ∑ i,∑ j,((A+E) i j)^4 := by
    simp only [mul_sum,←sum_add_distrib]
    refine sum_le_sum fun i _=>sum_le_sum fun j _=>?_
    change (A i j)^4+4*((A i j)^3*E i j)≤(A i j+E i j)^4
    have H : 0≤(E i j)^2*((E i j+2*A i j)^2+2*(A i j)^2) := by positivity
    nlinarith only [H]
  have hAD : ∀ i,(A+E) i i=0 := by intro i; simp only [Matrix.add_apply,hD,hED,add_zero]
  have hAS : ∀ i j,(A+E) i j=(A+E) j i := by intro i j; simp only [Matrix.add_apply,hA i j,hE i j]
  have h1 := walk4_eq_signedC4 (A : V→V→ℝ) hD hA
  have h2 := walk4_eq_signedC4 ((A+E) : V→V→ℝ) hAD hAS
  rw [effective_proxy_walk4_is_trace] at h1 h2
  have hG := effective_proxy_gradient_cycle_tangent_exact A E hA hE hD
  unfold effectiveProxyRowSquare at hG hRepeat ⊢
  simp only [Matrix.add_apply] at h2 hEntry
  dsimp only at hRepeat
  linarith only [hTrace,hRepeat,hEntry,h1,h2,hG]

#print axioms effective_proxy_walk4_is_trace
#print axioms effective_proxy_gradient_cycle_tangent_exact
#print axioms effective_proxy_signed_cycle_one_sided
end
end JSP960.TrueFourCycle
