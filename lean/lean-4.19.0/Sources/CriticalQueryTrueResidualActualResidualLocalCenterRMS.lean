module

public import CriticalQueryTrueResidualActualMeanCenteredGram
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem residual_mean_centered_gram_diag (G : SimpleGraph V) [DecidableRel G.Adj]
    (Δ B : ℝ) (hΔ : ∀ x,degreeReal G x≤Δ) (hB0 : 0≤B)
    (hB : ∀ x y,x≠y → residualRawTwoWalks G x y≤B) :
    ∀ x,residualColumnGram (residualMeanCenteredCodegree G) x x≤(1+B)*Δ^2 := by
  classical
  intro x
  have hN : (Fintype.card V:ℝ)≠0 := by
    have : Nonempty V := ⟨x⟩
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hΔ0 : 0≤Δ := (Nat.cast_nonneg _).trans (hΔ x)
  rw [residual_mean_centered_gram_identity G x x hN]
  have hOff (u : V) : residualRawTwoWalks G u x*residualRawTwoWalks G u x≤
      (if u=x then Δ^2 else 0)+B*residualRawTwoWalks G u x := by
    by_cases he : u=x
    · subst u
      have hxx : residualRawTwoWalks G x x=degreeReal G x := by
        unfold residualRawTwoWalks degreeReal hostHits neighbors
        simp only [hostHits,filter_filter,and_self]
      rw [hxx,ite_eq_left rfl]
      rw [←pow_two]
      exact (pow_le_pow_left₀ (Nat.cast_nonneg _) (hΔ x) 2).trans
        (le_add_of_nonneg_right (mul_nonneg hB0 (Nat.cast_nonneg _)))
    · rw [ite_eq_right he,zero_add]
      exact mul_le_mul_of_nonneg_right (hB u x he) (Nat.cast_nonneg _)
  have hSum : (∑ u,residualRawTwoWalks G u x)≤Δ^2 := by
    rw [residualRawTwoWalks_column_sum]
    refine (sum_le_sum (fun u _=>hΔ u)).trans ?_
    rw [sum_const,nsmul_eq_mul,pow_two]
    exact mul_le_mul_of_nonneg_right (hΔ x) hΔ0
  have hm : 0≤residualRawColumnMean G x*(∑ u,residualRawTwoWalks G u x) := by
    unfold residualRawColumnMean residualRawTwoWalks
    positivity
  unfold residualColumnGram
  apply (sub_le_self _ hm).trans
  refine (sum_le_sum (fun u _=>hOff u)).trans ?_
  rw [sum_add_distrib,←mul_sum]
  simp only [sum_ite_eq',mem_univ,ite_true]
  exact (add_le_add_right (mul_le_mul_of_nonneg_left hSum hB0) _).trans_eq (by ring)

theorem true_residual_degree_variance_local_center
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finset V) (D A Off : ℝ)
    (Δ B : ℕ) (hΔ : ∀ x,(neighbors G x).card≤Δ)
    (hCodeg : ∀ x y,x≠y → (hostHits G x (neighbors G y)).card≤B)
    (hOff0 : 0≤Off)
    (hDiag : ∀ x,residualColumnGram (residualMeanCenteredCodegree G) x x≤A)
    (hOff : ∀ x y,x≠y→ residualColumnGram (residualMeanCenteredCodegree G) x y≤Off) :
    let U := residualClosedHole G univ P
    let centered := D-(∑ y∈P,residualRawColumnMean G y)
    ∑ x∈U,(((hostHits G x U).card:ℝ)-centered)^2 ≤
      3*((∑ x,(degreeReal G x-D)^2)+
        ((P.card:ℝ)*A+(P.card:ℝ)^2*Off)+
        2*(Δ:ℝ)*(P.card.choose 2*B:ℕ)+(B:ℝ)*(P.card.choose 2*B:ℕ)^2) := by
  classical
  dsimp only
  let U := residualClosedHole G univ P
  let C x := ∑ y∈P,residualMeanCenteredCodegree G x y
  let O x := (residualOvercount G P x:ℝ)
  have hUp (x : V) (hx : x∈U) :
      (((hostHits G x U).card:ℝ)-(D-(∑ y∈P,residualRawColumnMean G y)))^2 ≤
        3*((degreeReal G x-D)^2+(C x)^2+(O x)^2) := by
    have he := residual_degree_real_decomposition G P D 0 x hx
    have hN : neighbors G x∩P=∅ := by
      ext y
      simp only [notMem_empty,iff_false]
      intro hy
      have hY := mem_inter.mp hy
      obtain ⟨_,_,h⟩ := (mem_residualClosedHole_iff G univ P x).mp hx
      exact h y hY.2 (mem_filter.mp hY.1).2
    simp only [zero_mul,sub_zero,hN,empty_sdiff,card_empty,Nat.cast_zero] at he
    have hRaw : (∑ y∈P,codegreeOff G y x)=(∑ y∈P,residualRawTwoWalks G x y) := by
      apply sum_congr rfl
      intro y hy
      have hNe : y≠x := fun he=>
        ((mem_residualClosedHole_iff G univ P x).mp hx).2.1 (he ▸ hy)
      rw [residualRawTwoWalks_comm]
      simp [codegreeOff,hNe,residualRawTwoWalks]
    rw [hRaw] at he
    have hC : C x=(∑ y∈P,residualRawTwoWalks G x y)-(∑ y∈P,residualRawColumnMean G y) := by
      unfold C residualMeanCenteredCodegree
      rw [sum_sub_distrib]
    have hh : ((hostHits G x U).card:ℝ)-(D-(∑ y∈P,residualRawColumnMean G y))=
        (degreeReal G x-D)-C x+O x := by
      change ((hostHits G x U).card:ℝ)-D=degreeReal G x-D-(∑ y∈P,residualRawTwoWalks G x y)+O x at he
      rw [hC]
      linarith only [he]
    rw [hh]
    set a := degreeReal G x-D
    set b := C x
    set c := O x
    nlinarith only [sq_nonneg (a+b),sq_nonneg (a-c),sq_nonneg (b+c)]
  have h1 : (∑ x∈U,(degreeReal G x-D)^2)≤∑ x,(degreeReal G x-D)^2 :=
    sum_le_sum_of_subset_of_nonneg (subset_univ U) (fun x _ _=>sq_nonneg _)
  have h2 : (∑ x∈U,(C x)^2)≤(P.card:ℝ)*A+(P.card:ℝ)^2*Off :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ U) (fun x _ _=>sq_nonneg (C x))).trans
      (residual_centered_column_sum_bound _ P A Off hOff0 hDiag hOff)
  have h3 : (∑ x∈U,(O x)^2)≤2*(Δ:ℝ)*(P.card.choose 2*B:ℕ)+(B:ℝ)*(P.card.choose 2*B:ℕ)^2 :=
    residual_overcount_square_codegree_bound G U P Δ B hΔ hCodeg
  apply (sum_le_sum (s:=U) (fun x hx=>hUp x hx)).trans
  simp only [←mul_sum,sum_add_distrib]
  linarith only [h1,h2,h3]

end
end JSP960.CriticalQuery.FixedSample

