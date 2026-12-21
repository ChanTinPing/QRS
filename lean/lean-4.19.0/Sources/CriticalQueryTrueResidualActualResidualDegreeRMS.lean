module

public import CriticalQueryTrueResidualActualOverlapEnergy
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- True late-hole degree RMS, uniformly over the entire processed set.
The overlap is paid via the physical adjacency Gram, not the maximum
overlap at a root. -/
theorem true_residual_degree_variance_codegree_budget
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finset V) (D θ A B' : ℝ)
    (Δ B : ℕ) (hΔ : ∀ x,(neighbors G x).card≤Δ)
    (hCodeg : ∀ x y,x≠y → (hostHits G x (neighbors G y)).card≤B)
    (hB' : 0≤B')
    (hDiag : ∀ x,residualColumnGram (fun u z=>codegreeOff G z u-θ) x x≤A)
    (hOff : ∀ x y,x≠y → residualColumnGram (fun u z=>codegreeOff G z u-θ) x y≤B') :
    let U := residualClosedHole G univ P
    ∑ x∈U,(((hostHits G x U).card:ℝ)-(D-θ*P.card))^2 ≤
      3*((∑ x,(degreeReal G x-D)^2)+
        ((P.card:ℝ)*A+(P.card:ℝ)^2*B')+
        2*(Δ:ℝ)*(P.card.choose 2*B:ℕ)+(B:ℝ)*(P.card.choose 2*B:ℕ)^2) := by
  classical
  dsimp only
  let U := residualClosedHole G univ P
  let C x := ∑ y∈P,(codegreeOff G y x-θ)
  let O x := (residualOvercount G P x:ℝ)
  have hUp (x : V) (hx : x∈U) :
      (((hostHits G x U).card:ℝ)-(D-θ*P.card))^2 ≤
        3*((degreeReal G x-D)^2+(C x)^2+(O x)^2) := by
    rw [residual_degree_real_decomposition G P D θ x hx]
    have hN : neighbors G x∩P=∅ := by
      ext y
      simp only [not_mem_empty,iff_false]
      intro hy
      have hY := mem_inter.mp hy
      obtain ⟨_,_,h⟩ := (mem_residualClosedHole_iff G univ P x).mp hx
      exact h y hY.2 (mem_filter.mp hY.1).2
    rw [hN,empty_sdiff,card_empty,Nat.cast_zero,sub_zero]
    change ((degreeReal G x-D)-C x+O x)^2≤_
    set a := degreeReal G x-D
    set b := C x
    set c := O x
    nlinarith only [sq_nonneg (a+b),sq_nonneg (a-c),sq_nonneg (b+c)]
  have h1 : (∑ x∈U,(degreeReal G x-D)^2)≤∑ x,(degreeReal G x-D)^2 :=
    sum_le_sum_of_subset_of_nonneg (subset_univ U) (fun x _ _=>sq_nonneg _)
  have h2 : (∑ x∈U,(C x)^2)≤(P.card:ℝ)*A+(P.card:ℝ)^2*B' :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ U) (fun x _ _=>sq_nonneg (C x))).trans
      (residual_centered_column_sum_bound _ P A B' hB' hDiag hOff)
  have h3 : (∑ x∈U,(O x)^2)≤2*(Δ:ℝ)*(P.card.choose 2*B:ℕ)+(B:ℝ)*(P.card.choose 2*B:ℕ)^2 :=
    residual_overcount_square_codegree_bound G U P Δ B hΔ hCodeg
  apply (sum_le_sum (s:=U) (fun x hx=>hUp x hx)).trans
  simp only [←mul_sum,sum_add_distrib]
  linarith only [h1,h2,h3]

end
end JSP960.CriticalQuery.FixedSample

