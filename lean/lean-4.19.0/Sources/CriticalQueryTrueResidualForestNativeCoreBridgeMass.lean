module

public import CriticalQueryTrueResidualForestNativeCorePower
public import CriticalQueryTrueResidualForestNativeCoreMass
public import CriticalQueryTrueResidualForestNativeRingDecay
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem forest_core_bridge_mass_power (A : V→V→ℝ) (q lam nu : ℝ) (φ C : V→ℝ)
    (R : ℝ) (hq : 0<q) (hl : 0<lam) (hν : nu=q*lam) (hν₁ : nu<1)
    (hA : ∀ x y,0≤A x y)
    (hφ : ∀ x,1/2≤φ x∧φ x≤2)
    (hev : ∀ x,(∑ y,A x y*φ y)=lam*φ x)
    (hC : ∀ x,0≤C x∧C x≤R) (M : ℕ) :
    (∑ j∈range M,∑ x : V,∑ y : V,
      C x*C y*q^j*forestKernelIterate univ A (forestPointAtom y) (j+1) x)≤
    4*(Fintype.card V:ℝ)*R^2/(q*(1-nu)) := by
  let P := forestPerronTransition A lam φ
  have hP (x y : V) : 0≤P x y := by
    unfold P forestPerronTransition
    exact div_nonneg (mul_nonneg (hA x y) (by have := (hφ y).1; linarith))
      (mul_nonneg hl.le (by have := (hφ x).1; linarith))
  have hφ' (x : V) : 0<φ x := by have := (hφ x).1; linarith
  have hν0 : 0≤nu := hν ▸ (by positivity)
  have hrow (j : ℕ) (x : V) :
      ∑ y : V, forestKernelIterate univ P (forestPointAtom y) j x=1 := by
    induction j generalizing x with
    | zero => simp [forestKernelIterate,forestPointAtom]
    | succ j ih =>
      change (∑ y : V,∑ v : V,P x v*forestKernelIterate univ P (forestPointAtom y) j v)=1
      rw [sum_comm]
      simp_rw [←mul_sum,ih,mul_one]
      unfold P forestPerronTransition
      rw [←sum_div,hev]
      exact div_self (mul_ne_zero hl.ne' (hφ' x).ne')
  have hnon (j : ℕ) (x y : V) :
      0≤forestKernelIterate univ P (forestPointAtom y) j x := by
    induction j generalizing x with
    | zero => unfold forestKernelIterate forestPointAtom; split <;> positivity
    | succ j ih =>
      exact sum_nonneg (fun z _=>mul_nonneg (hP x z) (ih z))
  have hmul (x y : V) (j : ℕ) :
      q^j*forestKernelIterate univ A (forestPointAtom y) (j+1) x =
      (φ x/φ y)*(nu^(j+1)/q)*forestKernelIterate univ P (forestPointAtom y) (j+1) x := by
    rw [forest_perron_atom_exact A lam φ hl.ne' (fun x=>(hφ' x).ne')]
    rw [hν,mul_pow]
    have hq0 : q^(j+1)=q^j*q := pow_succ _ _
    rw [hq0]
    have hl0 : lam^(j+1)≠0 := pow_ne_zero _ hl.ne'
    have hX : φ x≠0 := (hφ' x).ne'
    have hY : φ y≠0 := (hφ' y).ne'
    field_simp only [hq.ne',hl0,hX,hY]
    ring
  have hx (j : ℕ) (x : V) :
      (∑ y : V,C x*C y*q^j*forestKernelIterate univ A (forestPointAtom y) (j+1) x)
      ≤ (4*R^2/q)*nu^j := by
    have hh (y : V) : φ x/φ y≤4 := (div_le_iff₀ (hφ' y)).mpr (by
      have := (hφ x).2
      have := (hφ y).1
      linarith)
    have hnu : nu^(j+1)≤nu^j :=
      pow_le_pow_of_le_one hν0 hν₁.le (by omega)
    have H (y : V) :
        C x*C y*q^j*forestKernelIterate univ A (forestPointAtom y) (j+1) x ≤
        ((4*R^2/q)*nu^j)*forestKernelIterate univ P (forestPointAtom y) (j+1) x := by
      rw [mul_assoc (C x*C y),hmul,←mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (hnon _ _ _)
      have hR : 0≤R := (hC x).1.trans (hC x).2
      calc
        C x*C y*(φ x/φ y*(nu^(j+1)/q)) ≤
            (R*R)*(4*(nu^j/q)) := by
          exact mul_le_mul (mul_le_mul (hC x).2 (hC y).2 (hC y).1 hR)
            (mul_le_mul (hh y) (div_le_div_of_nonneg_right hnu hq.le) (by positivity) (by norm_num))
            (mul_nonneg (div_nonneg (hφ' x).le (hφ' y).le) (by positivity)) (by positivity)
        _ = _ := by ring
    calc
      _ ≤ ∑ y : V,((4*R^2/q)*nu^j)*forestKernelIterate univ P (forestPointAtom y) (j+1) x :=
        sum_le_sum fun y _=>H y
      _ = _ := by rw [←mul_sum,hrow,mul_one]
  calc
    _ ≤ ∑ j∈range M,∑ _x : V,(4*R^2/q)*nu^j :=
      sum_le_sum fun j _=>sum_le_sum fun x _=>hx j x
    _ = (Fintype.card V:ℝ)*(4*R^2/q)*(∑ j∈range M,nu^j) := by
      simp only [sum_const,nsmul_eq_mul,card_univ,mul_assoc,←mul_sum]
    _ ≤ (Fintype.card V:ℝ)*(4*R^2/q)*(1/(1-nu)) := by
      exact mul_le_mul_of_nonneg_left (forest_cycle_geometric_sum nu hν0 hν₁ M) (by positivity)
    _ = _ := by rw [div_eq_mul_inv (1:ℝ),one_mul, ← div_eq_mul_inv,←mul_div_assoc,div_div]; ring

#print axioms forest_core_bridge_mass_power
end
end JSP960.CriticalQuery.FixedSample
