module

public import Response.SATSign.IteratedDifference
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Tactic.Ring
@[expose] public section

namespace Response.SATSign
open Set Finset Polynomial

private theorem iterate_deriv_eval (p : ℝ[X]) (n : ℕ) :
    ((deriv^[n]) (fun x => p.eval x)) = fun x => (derivative^[n] p).eval x := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply]
    rw [show (deriv fun x => p.eval x) = fun x => p.derivative.eval x from funext (fun x => (p.hasDerivAt x).deriv)]
    exact ih p.derivative

private theorem derivative_top (p : ℝ[X]) (n : ℕ) (hp : p.natDegree ≤ n) :
    derivative^[n] p = C ((n.factorial:ℝ)*p.coeff n) := by
  ext m
  rw [coeff_iterate_derivative]
  cases m with
  | zero => simp [Nat.descFactorial_self,nsmul_eq_mul]
  | succ m =>
    rw [coeff_eq_zero_of_natDegree_lt (p:=p) (by omega)]
    simp

/-- Lagrange remainder in the form used by a single stored moment query.
The mesh may supply the target at any position in the sorted list. -/
theorem interpolation_error {a b : ℝ} (n : ℕ) (hn : 0 < n)
    (x : Fin (n+1) → ℝ) (hx : StrictMono x) (t : Fin (n+1)) (hm : ∀ i, x i ∈ Icc a b)
    (f : ℝ → ℝ) (p : ℝ[X]) (hp : p.natDegree < n)
    (hfit : ∀ i ≠ t, p.eval (x i) = f (x i))
    {U : Set ℝ} (hU : IsOpen U) (hsub : Icc a b ⊆ U)
    (hdf : ∀ k<n, DifferentiableOn ℝ ((deriv^[k]) f) U)
    (hcf : ContinuousOn ((deriv^[n]) f) (Icc a b))
    {M : ℝ} (hM : ∀ y ∈ Icc a b, |((deriv^[n]) f) y| ≤ M) :
    |f (x t)-p.eval (x t)| ≤ M/(n.factorial:ℝ) * |∏ i ∈ univ.erase t, (x t-x i)| := by
  let S : Finset (Fin (n+1)) := univ.erase t
  let Q : ℝ[X] := ∏ i ∈ S, (X-C (x i))
  have hcard : S.card = n := by simp [S]
  have hQ : Q.natDegree = n := by
    unfold Q
    rw [natDegree_prod_of_monic S (fun i => X-C (x i)) (fun i _ => monic_X_sub_C (x i))]
    simpa using hcard
  have hco : Q.coeff n = 1 := by
    have h := (monic_prod_X_sub_C x S : Monic Q)
    rw [← hQ]
    exact h
  have hval (y : ℝ) : Q.eval y = ∏ i ∈ S, (y-x i) := by
    unfold Q
    rw [eval_prod]
    simp
  have hnz : Q.eval (x t) ≠ 0 := by
    rw [hval]
    apply prod_ne_zero_iff.mpr
    intro i hi
    exact sub_ne_zero.mpr (hx.injective.ne (Ne.symm (mem_erase.mp hi).1))
  let k := (f (x t)-p.eval (x t))/Q.eval (x t)
  let F : ℝ[X] := p+C k*Q
  have hFd : F.natDegree ≤ n := by
    apply le_trans (natDegree_add_le _ _)
    exact max_le hp.le ((natDegree_C_mul_le _ _).trans_eq hQ)
  have hFk : F.coeff n = k := by
    simp [F,coeff_eq_zero_of_natDegree_lt hp,coeff_C_mul,hco]
  have hFfit (i : Fin (n+1)) : F.eval (x i) = f (x i) := by
    by_cases hi : i=t
    · subst i
      simp [F,k,div_mul_cancel₀ _ hnz]
    · have hv : Q.eval (x i) = 0 := by
        rw [hval]
        exact prod_eq_zero (mem_erase.mpr ⟨hi,mem_univ i⟩) (sub_self _)
      simp [F,hv,hfit i hi]
  have hFre (j : ℕ) : Continuous ((deriv^[j]) (fun x => F.eval x)) := by
    rw [iterate_deriv_eval]
    exact (show Differentiable ℝ (fun x => (derivative^[j] F).eval x) from
      fun x => ((derivative^[j] F).hasDerivAt x).differentiableAt).continuous
  have hFrd : ∀ j<n, DifferentiableOn ℝ ((deriv^[j]) (fun x => F.eval x)) U := by
    intro j _
    rw [iterate_deriv_eval]
    exact (fun y _ => ((derivative^[j] F).hasDerivAt y).differentiableAt.differentiableWithinAt)
  have hEq (j : ℕ) (hj : j≤n) :=
    iterate_deriv_sub_on hU j f (fun x => F.eval x)
      (fun i hi => hdf i (by omega)) (fun i hi => hFrd i (by omega))
  have hCF (j : ℕ) (hj : j≤n) :
      ContinuousOn ((deriv^[j]) (fun x => f x-F.eval x)) (Icc a b) := by
    have hf' : ContinuousOn ((deriv^[j]) f) (Icc a b) := by
      rcases eq_or_lt_of_le hj with rfl|hj
      · exact hcf
      · exact ((hdf j hj).continuousOn).mono hsub
    exact (hf'.sub (hFre j).continuousOn).congr (fun x hx => hEq j hj (hsub hx))
  obtain ⟨y,hy,hder⟩ := repeated_rolle n (fun x => f x-F.eval x) x hx hm hCF
    (fun i => sub_eq_zero.mpr (hFfit i).symm)
  rw [hEq n le_rfl (hsub hy),iterate_deriv_eval,derivative_top F n hFd,hFk] at hder
  simp only [eval_C] at hder
  have hr : ((deriv^[n]) f) y = (n.factorial:ℝ)*k := sub_eq_zero.mp hder
  have hS := hM y hy
  have hp' : (0:ℝ) < (n.factorial:ℝ) := by positivity
  rw [hr,abs_mul,abs_of_nonneg hp'.le] at hS
  have hk : |k| ≤ M/(n.factorial:ℝ) := (le_div_iff₀ hp').2 (by linarith [mul_comm |k| (n.factorial:ℝ)])
  have hh : f (x t)-p.eval (x t) = k*Q.eval (x t) := (div_mul_cancel₀ _ hnz).symm
  rw [hh,abs_mul,hval]
  exact mul_le_mul_of_nonneg_right hk (abs_nonneg _)

end Response.SATSign
