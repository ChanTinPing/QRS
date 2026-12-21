module

public import CriticalQueryTrueResidualForestActualHoleDensityOmit
public import CriticalQueryTrueResidualForestSixthWalk
public import CriticalQueryTrueResidualForestSpectralHoles
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V]

theorem forest_signed_density_compression_rms
    (H K : Finset V) (hKH : K⊆H) (A : V→V→ℝ) (hSym : ∀ x y,A x y=A y x)
    (D L : ℝ) (hL : 0≤L) (hH : 0<(H.card:ℝ)) (hK : 0<(K.card:ℝ))
    (hMean : ∑ x ∈ H,forestHostDegree H A x=(H.card:ℝ)*D)
    (hOp : ∀ f : V→ℝ,forestSq H
      (forestKernelApply H (fun x y=>A x y-D/(H.card:ℝ)) f)≤L^2*forestSq H f) :
    let J := H\K
    let U := ∑ x∈H,(forestHostDegree H A x-D)^2
    |(∑ x∈K,∑ y∈K,A x y)/(K.card:ℝ)^2-D/(H.card:ℝ)|≤
      (2*Real.sqrt ((J.card:ℝ)*U)+L*(J.card:ℝ))/(K.card:ℝ)^2 := by
  dsimp only
  let J := H\K
  let p := D/(H.card:ℝ)
  let U := ∑ x∈H,(forestHostDegree H A x-D)^2
  let e := fun x=>forestHostDegree H A x-D
  let C := fun x y=>A x y-p
  have hJ : J⊆H := sdiff_subset
  have hU0 : 0≤U := sum_nonneg (fun _ _=>sq_nonneg _)
  have hh : p*(H.card:ℝ)=D := by
    unfold p
    field_simp
  have he : forestAdjacencyDiscrepancy H A p=0 := by
    unfold forestAdjacencyDiscrepancy
    change (∑ x∈H,forestHostDegree H A x)-p*(H.card:ℝ)^2=0
    rw [hMean]
    nlinarith only [hh]
  have hRow : |∑ x∈J,e x|≤Real.sqrt ((J.card:ℝ)*U) := by
    have h0 := sum_mul_sq_le_sq_mul_sq J e (fun _=>(1:ℝ))
    simp only [mul_one,one_pow,sum_const,nsmul_eq_mul] at h0
    have h1 : ∑ x∈J,e x^2≤U :=
      sum_le_sum_of_subset_of_nonneg hJ (fun _ _ _=>sq_nonneg _)
    apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [sq_abs,Real.sq_sqrt (by positivity)]
    exact h0.trans (by nlinarith only [mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg J.card)])
  have hJOp := forest_signed_kernel_compression J H hJ C L hOp
  let f := forestKernelApply J C (fun _=>1)
  have hSq : forestSq J f≤L^2*(J.card:ℝ) := by
    have h := hJOp (fun _=>1)
    change forestSq J f≤_ at h
    unfold forestSq at h
    simpa only [one_pow,sum_const,nsmul_eq_mul,mul_one] using h
  have hC : (∑ x∈J,f x)=forestAdjacencyDiscrepancy J A p := by
    unfold f C forestKernelApply forestAdjacencyDiscrepancy
    simp only [mul_one,sum_sub_distrib,sum_const,nsmul_eq_mul]
    ring
  have hBlock : |forestAdjacencyDiscrepancy J A p|≤L*(J.card:ℝ) := by
    rw [←hC]
    have h0 := sum_mul_sq_le_sq_mul_sq J f (fun _=>(1:ℝ))
    simp only [mul_one,one_pow,sum_const,nsmul_eq_mul] at h0
    have h1 := mul_le_mul_of_nonneg_right hSq (Nat.cast_nonneg J.card)
    unfold forestSq at h1
    apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
    rw [sq_abs]
    change (∑ x∈J,f x)^2≤_
    nlinarith only [h0,h1]
  have hS := forest_density_delete_identity H K hKH A hSym p
  change _=2*(∑ x∈J,((∑ y∈H,A x y)-p*(H.card:ℝ)))-forestAdjacencyDiscrepancy J A p at hS
  rw [he,zero_sub,hh] at hS
  change -forestAdjacencyDiscrepancy K A p=2*(∑ x∈J,e x)-forestAdjacencyDiscrepancy J A p at hS
  have hAK : |forestAdjacencyDiscrepancy K A p|≤2*Real.sqrt ((J.card:ℝ)*U)+L*(J.card:ℝ) := by
    rw [←abs_neg (forestAdjacencyDiscrepancy K A p),hS]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
    exact add_le_add (mul_le_mul_of_nonneg_left hRow (by norm_num)) hBlock
  have hc : (∑ x∈K,∑ y∈K,A x y)/(K.card:ℝ)^2-p =
      forestAdjacencyDiscrepancy K A p/(K.card:ℝ)^2 := by
    unfold forestAdjacencyDiscrepancy
    field_simp [hK.ne']; ring
  rw [show D/(H.card:ℝ)=p from rfl,hc,abs_div,abs_of_nonneg (sq_nonneg (K.card:ℝ))]
  exact div_le_div_of_nonneg_right hAK (sq_nonneg _)

#print axioms forest_signed_density_compression_rms
end
end JSP960.CriticalQuery.FixedSample

