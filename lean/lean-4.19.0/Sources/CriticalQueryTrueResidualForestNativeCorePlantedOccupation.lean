module

public import CriticalQueryTrueResidualForestNativeCoreJanossyTV
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V]

theorem forest_perron_sum_propagation (A : V→V→ℝ) (lam : ℝ) (φ f : V→ℝ)
    (hlam : 0<lam) (hA : ∀ x y,0≤A x y) (hsym : ∀ x y,A x y=A y x)
    (hφ : ∀ x,1/2≤φ x ∧ φ x≤2)
    (hev : ∀ x,(∑ y,A x y*φ y)=lam*φ x)
    (hf : ∀ x,0≤f x) (j : ℕ) :
    (∑ x : V,forestKernelIterate univ A f j x)≤4*lam^j*(∑ x : V,f x) := by
  have hn (i : ℕ) (x : V) : 0≤forestKernelIterate univ A f i x := by
    induction i generalizing x with
    | zero => exact hf x
    | succ i ih => exact sum_nonneg (fun y _=>mul_nonneg (hA x y) (ih y))
  have he (i : ℕ) :
      (∑ x : V,φ x*forestKernelIterate univ A f i x)=lam^i*(∑ x : V,φ x*f x) := by
    induction i with
    | zero => simp [forestKernelIterate]
    | succ i ih =>
      change (∑ x : V,φ x*(∑ y : V,A x y*forestKernelIterate univ A f i y))=_
      simp_rw [mul_sum]
      rw [sum_comm]
      have hZ (x y : V) : φ x*(A x y*forestKernelIterate univ A f i y)=
          (A y x*φ x)*forestKernelIterate univ A f i y := by rw [hsym x y]; ring
      simp_rw [hZ,←sum_mul,hev,mul_assoc,←mul_sum,ih]
      rw [pow_succ']
      ring
  have h₁ : (∑ x : V,forestKernelIterate univ A f j x)≤
      2*(∑ x : V,φ x*forestKernelIterate univ A f j x) := by
    rw [mul_sum]
    apply sum_le_sum
    intro x _
    have h := mul_le_mul_of_nonneg_right (hφ x).1 (hn j x)
    linarith only [h]
  have h₂ : (∑ x : V,φ x*f x)≤2*(∑ x : V,f x) := by
    rw [mul_sum]
    exact sum_le_sum fun x _=>mul_le_mul_of_nonneg_right (hφ x).2 (hf x)
  calc
    _ ≤ _ := h₁
    _ = 2*(lam^j*(∑ x : V,φ x*f x)) := by rw [he]
    _ ≤ 2*(lam^j*(2*(∑ x : V,f x))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₂ (pow_nonneg hlam.le j)) (by norm_num)
    _ = _ := by ring

theorem forest_planted_root_degree_occupation (A : V→V→ℝ) (q lam nu R : ℝ) (φ f roots : V→ℝ)
    (hq : 0≤q) (hlam : 0<lam) (hν : nu=q*lam) (hν₁ : nu<1)
    (hA : ∀ x y,0≤A x y) (hsym : ∀ x y,A x y=A y x)
    (hφ : ∀ x,1/2≤φ x ∧ φ x≤2)
    (hev : ∀ x,(∑ y,A x y*φ y)=lam*φ x)
    (hf : ∀ x,0≤f x) (hR : 0≤R) (hroot : ∀ x,roots x≤R) (M : ℕ) :
    (∑ j∈range M,∑ x : V,roots x*q^j*forestKernelIterate univ A f j x) ≤
      4*R*(∑ x : V,f x)/(1-nu) := by
  have hν0 : 0≤nu := hν ▸ mul_nonneg hq hlam.le
  have hn (j : ℕ) (x : V) : 0≤forestKernelIterate univ A f j x := by
    induction j generalizing x with
    | zero => exact hf x
    | succ j ih => exact sum_nonneg (fun y _=>mul_nonneg (hA x y) (ih y))
  have hm (j : ℕ) :
      (∑ x : V,roots x*q^j*forestKernelIterate univ A f j x) ≤
      (4*R*(∑ x : V,f x))*nu^j := by
    calc
      _ ≤ ∑ x : V,(R*q^j)*forestKernelIterate univ A f j x :=
        sum_le_sum fun x _=>mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hroot x) (pow_nonneg hq _)) (hn _ _)
      _ = (R*q^j)*(∑ x : V,forestKernelIterate univ A f j x) := by rw [mul_sum]
      _ ≤ (R*q^j)*(4*lam^j*(∑ x : V,f x)) := mul_le_mul_of_nonneg_left
        (forest_perron_sum_propagation A lam φ f hlam hA hsym hφ hev hf j) (by positivity)
      _ = _ := by rw [hν,mul_pow]; ring
  refine (sum_le_sum fun j _=>hm j).trans ?_
  rw [←mul_sum]
  exact (mul_le_mul_of_nonneg_left (forest_cycle_geometric_sum nu hν0 hν₁ M)
    (mul_nonneg (by positivity) (sum_nonneg fun x _=>hf x))).trans_eq (by ring)

#print axioms forest_planted_root_degree_occupation
end
end JSP960.CriticalQuery.FixedSample
