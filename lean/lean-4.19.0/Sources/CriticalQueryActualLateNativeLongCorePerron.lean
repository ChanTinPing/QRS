module

public import CriticalQueryActualLateNativeLongCoreQuota
public import CriticalQueryTrueResidualForestNativeCoreMass
@[expose] public section

/-! For the long-core tail, a crude polynomial trace prefactor is
enough. Positivity of the genuine Perron eigenfunction alone gives the
geometric factor; no six-cycle asymptotic or conditioned moment is used. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization Reference
open scoped Classical
noncomputable section

variable {X : Type*} [Fintype X] [DecidableEq X]

theorem native_stochastic_kernel_atom_unit (P : X→X→ℝ)
    (hP : ∀ x y,0≤P x y) (hRow : ∀ x,∑ y,P x y=1) (l : ℕ) (x y : X) :
    0≤forestKernelIterate univ P (forestPointAtom y) l x ∧
    forestKernelIterate univ P (forestPointAtom y) l x≤1 := by
  induction l generalizing x with
  | zero => by_cases h : x=y <;> simp [forestKernelIterate,forestPointAtom,h]
  | succ l ih =>
    simp only [forestKernelIterate,forestKernelApply]
    constructor
    · exact sum_nonneg (fun z _=>mul_nonneg (hP x z) ((ih z).1))
    · rw [←hRow x]
      exact sum_le_sum (fun z _=>by simpa using mul_le_mul_of_nonneg_left ((ih z).2) (hP x z))

theorem native_true_perron_long_trace
    (A : X→X→ℝ) (lam : ℝ) (hlam : 0<lam) (φ : X→ℝ) (hφ : ∀ x,0<φ x)
    (hA : ∀ x y,0≤A x y) (hRow : ∀ x,∑ y,A x y*φ y=lam*φ x)
    (q : ℝ) (hq : 0≤q) (l : ℕ) (hl : 0<l) :
    q^l*forestWalkTrace univ A l≤(Fintype.card X:ℝ)*(q*lam)^l := by
  classical
  let P := forestPerronTransition A lam φ
  have hP (x y : X) : 0≤P x y := div_nonneg (mul_nonneg (hA x y) (hφ y).le) (mul_nonneg hlam.le (hφ x).le)
  have hSt (x : X) : ∑ y,P x y=1 := by
    unfold P forestPerronTransition
    rw [←sum_div,hRow]
    exact div_self (mul_ne_zero hlam.ne' (hφ x).ne')
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
  unfold forestWalkTrace
  rw [mul_sum]
  simp_rw [←forest_cyclic_root_mass_eq_return,forest_perron_root_mass_exact A lam φ
    hlam.ne' (fun x=>(hφ x).ne')]
  have h (x : X) : q^(m+1)*(lam^(m+1)*forestKernelIterate univ P (forestPointAtom x) (m+1) x)≤(q*lam)^(m+1) := by
    rw [mul_pow,←mul_assoc]
    exact (mul_le_mul_of_nonneg_left (native_stochastic_kernel_atom_unit P hP hSt (m+1) x x).2
      (mul_nonneg (pow_nonneg hq _) (pow_nonneg hlam.le _))).trans_eq (mul_one _)
  refine (sum_le_sum (fun x _=>h x)).trans_eq ?_
  simp

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem native_fine_acyclic_failure_perron
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (r M : ℕ) (hr : r≤U.card) (hr0 : 0<r)
    [Fintype (Fin r↪↥U)] [Nonempty (Fin r↪↥U)]
    (lam : ℝ) (hlam : 0<lam) (φ : U→ℝ) (hφ : ∀ x,0<φ x)
    (hEigen : ∀ x : U,(∑ y : U,forestAdjMatrix G x y*φ y)=lam*φ x)
    (hν : ((r:ℝ)/U.card)*lam<1) :
    let K := (range (M+1)).filter (fun l=>3≤l)
    let ν := ((r:ℝ)/U.card)*lam
    pathMean (uniformFinite (Fin r↪↥U)) (fun e=>
      if (nativeCyclicFineInjectionKey G U r K e).2.2≠true then (1:ℝ) else 0)≤
      (U.card:ℝ)*ν^(M+1)/(1-ν) := by
  intro K ν
  apply native_fine_acyclic_failure_le_long_core_trace G U r M hr hr0 _ ν
    (by positivity) (by unfold ν; positivity) hν
  intro l hL
  have hh := native_true_perron_long_trace (forestAdjMatrix (G.comap (Subtype.val : U→V)))
    lam hlam φ hφ (fun x y=>by unfold forestAdjMatrix; split <;> norm_num)
    hEigen ((r:ℝ)/U.card) (by positivity) l (by omega)
  simpa only [Fintype.card_coe] using hh

#print axioms native_fine_acyclic_failure_perron
end
end JSP960.CriticalQuery.FixedSample

