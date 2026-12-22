module

public import CriticalQueryTrueResidualForestNativeRingPhysicalTrace
public import CriticalQueryTrueResidualForestNativeRingHost
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
theorem forest_atomic_power_restrict_mono (H R : Finset V) (hHR : H⊆R)
    (A : V→V→ℝ) (hA : ∀ x y,0≤A x y) (y : H) (j : ℕ) (x : H) :
    forestKernelIterate univ (fun (a b : H)=>A a b) (forestPointAtom y) j x ≤
      forestKernelIterate R A (forestPointAtom (y : V)) j (x : V) := by
  induction j generalizing x with
  | zero =>
    have hi : x=y↔(x:V)=(y:V) := Subtype.ext_iff
    by_cases h : x=y
    · simp [forestKernelIterate,forestPointAtom,h]
    · simp only [forestKernelIterate,forestPointAtom,ite_eq_right h,ite_eq_right (mt hi.mpr h),le_refl]
  | succ j ih =>
    simp only [forestKernelIterate,forestKernelApply]
    calc
      _ ≤ ∑ u : H,A x u*forestKernelIterate R A (forestPointAtom (y : V)) j u :=
        sum_le_sum (fun u _=>mul_le_mul_of_nonneg_left (ih u) (hA _ _))
      _ = ∑ u∈H,A x u*forestKernelIterate R A (forestPointAtom (y : V)) j u := sum_coe_sort H (fun u=>A (x:V) u*forestKernelIterate R A (forestPointAtom (y : V)) j u)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hHR (fun u hu _=>mul_nonneg (hA _ _)
          (forest_kernel_atom_iterate_nonneg R A (fun a _ b _=>hA a b) y j u hu))

omit [Fintype V] [DecidableEq V] in
theorem forest_kernel_iterate_smul_const (H : Finset V) (A : V→V→ℝ) (f : V→ℝ)
    (c : ℝ) (j : ℕ) (x : V) :
    forestKernelIterate H A (fun y=>c*f y) j x=c*forestKernelIterate H A f j x := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih =>
    simp only [forestKernelIterate,forestKernelApply,ih,mul_sum]
    exact sum_congr rfl (fun _ _=>by ring)

theorem forest_hole_perron_three_cap (H : Finset V)
    (A : V→V→ℝ) (hA : ∀ x y,0≤A x y) (lam : ℝ) (hLam : 0<lam)
    (φ : H→ℝ) (hφ : ∀x,1/2≤φ x∧φ x≤2)
    (C : ℝ) (hC : 0≤C)
    (h3 : ∀ x y,forestKernelIterate univ A (forestPointAtom y) 3 x≤C) (x y : H) :
    let P := forestPerronTransition (fun (x y : H)=>A x y) lam φ
    forestKernelIterate univ P (forestPointAtom y) 3 x≤4*C/lam^3 := by
  dsimp only
  have hp (v : H) : 0<φ v := by linarith [(hφ v).1]
  rw [forest_perron_kernel_iterate _ _ _ _ _ hLam.ne' (fun v=>(hp v).ne')]
  have he : (fun v=>φ v*forestPointAtom y v)=fun v=>φ y*forestPointAtom y v := by
    funext v
    by_cases h : v=y <;> simp [forestPointAtom,h]
  rw [he,forest_kernel_iterate_smul_const]
  have hD : 0<lam^3 := pow_pos hLam _
  apply (div_le_div_iff₀ (mul_pos hD (hp x)) hD).mpr
  have hh := (forest_atomic_power_restrict_mono H univ (subset_univ _) A hA y 3 x).trans (h3 x y)
  have hProd : φ y*forestKernelIterate univ (fun (x y : H)=>A x y) (forestPointAtom y) 3 x≤4*C*φ x := by
    refine (mul_le_mul_of_nonneg_left hh (hp y).le).trans ?_
    nlinarith only [mul_le_mul_of_nonneg_right (hφ y).2 hC,
      mul_le_mul_of_nonneg_right (hφ x).1 hC]
  calc
    _ ≤ (4*C*φ x)*lam^3 := mul_le_mul_of_nonneg_right hProd hD.le
    _ = _ := by ring

theorem forest_hole_perron_trace_from_three (H : Finset V)
    (A : V→V→ℝ) (hA : ∀ x y,0≤A x y) (lam : ℝ) (hLam : 0<lam)
    (φ : H→ℝ) (hφ : ∀x,1/2≤φ x∧φ x≤2)
    (hev : ∀ x : H,(∑ y : H,A x y*φ y)=lam*φ x) (C : ℝ) (hC : 0≤C)
    (h3 : ∀ x y,forestKernelIterate univ A (forestPointAtom y) 3 x≤C)
    (j : ℕ) (hj : 3≤j) :
    forestWalkTrace univ (forestPerronTransition (fun (x y : H)=>A x y) lam φ) j≤
      (H.card:ℝ)*(4*C/lam^3) := by
  let B := fun (x y : H)=>A x y
  let P := forestPerronTransition B lam φ
  have hp (v : H) : 0<φ v := by linarith [(hφ v).1]
  have hP (x y : H) : 0≤P x y := by
    unfold P forestPerronTransition
    exact div_nonneg (mul_nonneg (hA _ _) (hp _).le) (mul_pos hLam (hp _)).le
  have hRow (x : H) : ∑ y,P x y=1 := by
    unfold P forestPerronTransition B
    rw [←sum_div,hev,div_self (mul_ne_zero hLam.ne' (hp x).ne')]
  have hc (j : ℕ) (x y : H) :
      forestKernelIterate univ P (forestPointAtom y) (j+3) x≤4*C/lam^3 := by
    induction j generalizing x with
    | zero => exact forest_hole_perron_three_cap H A hA lam hLam φ hφ C hC h3 x y
    | succ j ih =>
      change (∑ u,P x u*forestKernelIterate univ P (forestPointAtom y) (j+3) u)≤_
      exact (sum_le_sum (fun u _=>mul_le_mul_of_nonneg_left (ih u) (hP x u))).trans_eq
        (by rw [←sum_mul,hRow,one_mul])
  have h := sum_le_sum (s:=(univ:Finset H)) (fun x _=>hc (j-3) x x)
  simp only [Nat.sub_add_cancel hj,sum_const,nsmul_eq_mul,card_univ,Fintype.card_coe] at h
  exact h

#print axioms forest_hole_perron_trace_from_three
end
end JSP960.CriticalQuery.FixedSample
