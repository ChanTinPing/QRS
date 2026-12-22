module

public import CriticalQueryTrueResidualForestNativeRingThreeCap
public import CriticalQueryTrueResidualForestNativeRingDecay
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem forest_perron_atom_exact (A : V→V→ℝ) (lam : ℝ) (φ : V→ℝ)
    (hLam : lam≠0) (hφ : ∀ x,φ x≠0) (m : ℕ) (x y : V) :
    forestKernelIterate univ (forestPerronTransition A lam φ) (forestPointAtom y) m x =
      φ y*forestKernelIterate univ A (forestPointAtom y) m x/(lam^m*φ x) := by
  rw [forest_perron_kernel_iterate _ _ _ _ _ hLam hφ]
  have h : (fun z=>φ z*forestPointAtom y z)=fun z=>φ y*forestPointAtom y z := by
    funext z
    by_cases hz : z=y <;> simp [forestPointAtom,hz]
  rw [h,forest_kernel_iterate_smul_const]

theorem forest_hole_perron_long_ear_prob (H : Finset V)
    (A : V→V→ℝ) (hA : ∀ x y,0≤A x y) (lam : ℝ) (hLam : 0<lam)
    (φ : H→ℝ) (hφ : ∀x,1/2≤φ x∧φ x≤2)
    (hev : ∀ x : H,(∑ y : H,A x y*φ y)=lam*φ x)
    (C q : ℝ) (hC : 0≤C) (hq : 0<q)
    (h3 : ∀ x y,forestKernelIterate univ A (forestPointAtom y) 3 x≤C)
    (m : ℕ) (hm : 3≤m) (x y : H) :
    q^(m-1)*forestKernelIterate univ (fun (a b : H)=>A a b) (forestPointAtom y) m x≤
      (16*C/(q*lam^3))*(q*lam)^m := by
  let B := fun (a b : H)=>A a b
  let P := forestPerronTransition B lam φ
  have hp (v : H) : 0<φ v := by linarith [(hφ v).1]
  have hP (a b : H) : 0≤P a b := by
    unfold P forestPerronTransition
    exact div_nonneg (mul_nonneg (hA _ _) (hp _).le) (mul_pos hLam (hp _)).le
  have hRow (a : H) : ∑ b,P a b=1 := by
    unfold P B forestPerronTransition
    rw [←sum_div,hev,div_self (mul_ne_zero hLam.ne' (hp a).ne')]
  have hc (j : ℕ) (x : H) :
      forestKernelIterate univ P (forestPointAtom y) (j+3) x≤4*C/lam^3 := by
    induction j generalizing x with
    | zero => exact forest_hole_perron_three_cap H A hA lam hLam φ hφ C hC h3 x y
    | succ j ih =>
      change (∑ u,P x u*forestKernelIterate univ P (forestPointAtom y) (j+3) u)≤_
      exact (sum_le_sum (fun u _=>mul_le_mul_of_nonneg_left (ih u) (hP x u))).trans_eq
        (by rw [←sum_mul,hRow,one_mul])
  have hc' := hc (m-3) x
  rw [Nat.sub_add_cancel hm] at hc'
  rw [show P=forestPerronTransition B lam φ from rfl,forest_perron_atom_exact B lam φ
    hLam.ne' (fun z=>(hp z).ne')] at hc'
  have h := (div_le_iff₀ (mul_pos (pow_pos hLam m) (hp x))).mp hc'
  have h2 : forestKernelIterate univ B (forestPointAtom y) m x≤(16*C/lam^3)*lam^m := by
    have hx : 0≤(4*C/lam^3)*lam^m := by positivity
    have hh : φ x≤4*φ y := by linarith [(hφ x).2,(hφ y).1]
    apply le_of_mul_le_mul_left _ (hp y)
    calc
      _ ≤ _ := h
      _ = ((4*C/lam^3)*lam^m)*φ x := by ring
      _ ≤ ((4*C/lam^3)*lam^m)*(4*φ y) := mul_le_mul_of_nonneg_left hh hx
      _ = _ := by ring
  refine (mul_le_mul_of_nonneg_left h2 (pow_nonneg hq.le _)).trans_eq ?_
  have e : q^m=q^(m-1)*q := by rw [←pow_succ,Nat.sub_add_cancel (show 1≤m by omega)]
  rw [mul_pow,e]
  field_simp [hq.ne',hLam.ne']

theorem forest_ear_weight_sum (I : Finset ℕ) (M : ℕ) (hI : I⊆range M)
    (W : ℕ→ℝ) (q B C nu : ℝ) (hq : 0≤q) (hB : 0≤B) (hC : 0≤C)
    (hν : 0≤nu) (hν1 : nu<1)
    (hMin : ∀ m∈I,2≤m)
    (h2 : W 2≤q*B) (hLong : ∀ m∈I,3≤m→W m≤C*nu^m) :
    ∑ m∈I,W m≤q*B+C/(1-nu) := by
  classical
  have hM (m : ℕ) (hm : m∈I) : W m≤(if m=2 then q*B else 0)+C*nu^m := by
    by_cases he : m=2
    · subst m; rw [ite_eq_left rfl]; exact h2.trans (le_add_of_nonneg_right (by positivity))
    · rw [ite_eq_right he,zero_add]; exact hLong m hm (by have := hMin m hm; omega)
  refine (sum_le_sum hM).trans ?_
  rw [sum_add_distrib,←mul_sum,sum_ite_eq']
  have hS : (∑ m∈I,nu^m)≤1/(1-nu) :=
    (sum_le_sum_of_subset_of_nonneg hI (fun _ _ _=>pow_nonneg hν _)).trans
      (forest_cycle_geometric_sum nu hν hν1 M)
  have hP : (if 2∈I then q*B else 0)≤q*B := by
    split
    · exact le_rfl
    · exact mul_nonneg hq hB
  have hL := mul_le_mul_of_nonneg_left hS hC
  simpa only [mul_one_div] using add_le_add hP hL

#print axioms forest_hole_perron_long_ear_prob
#print axioms forest_ear_weight_sum
end
end JSP960.CriticalQuery.FixedSample
