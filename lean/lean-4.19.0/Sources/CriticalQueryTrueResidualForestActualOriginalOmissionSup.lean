module

public import CriticalQueryTrueResidualForestActualAnchoredMeanRows
@[expose] public section
namespace JSP960.CriticalQuery.Predictable
open Finset SimpleGraph FixedSample
open scoped Classical
noncomputable section
variable {V : Type*}

theorem forest_original_omission_degree_sup
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (R S J : Finset V) (hJS : J⊆S) (K D : ℕ) (hJK : J.card≤K)
    (M c e k σ : ℝ) (hc : 0≤c) (hk : 0≤k) (hσ : 0≤σ)
    (hCap : ∀ x∈R,(R.filter (G.Adj x)).card≤D)
    (hOld : ∀ x∈R,|((R.filter (G.Adj x)).card:ℝ)-M|≤σ)
    (hRows : ¬∃ J⊆S,J.card≤K ∧
      ∃ v∈FixedSample.residualClosedHole G R (S\J),
        e+k*(∑ y∈R.filter (G.Adj v),|((R.filter (G.Adj y)).card:ℝ)-M|) ≤
          |((FixedSample.forestHoleRow G R (S\J) v).card:ℝ)-c*((R.filter (G.Adj v)).card:ℝ)|)
    (H : Finset V) (hEq : H=FixedSample.residualClosedHole G R (S\J))
    (hH : 0<(H.card:ℝ)) (hA : 0<forestActualMeanDegree H G) :
    ∀ x∈H,|((H.filter (G.Adj x)).card:ℝ)/forestActualMeanDegree H G-1|≤
      2*(e+k*(D:ℝ)*σ+c*σ)/forestActualMeanDegree H G := by
  have hHR : H⊆R := by rw [hEq,FixedSample.residualClosedHole]; exact sdiff_subset
  have hErr : ∀ x∈H,
      |((H.filter (G.Adj x)).card:ℝ)-c*((R.filter (G.Adj x)).card:ℝ)|≤e+k*(D:ℝ)*σ := by
    intro x hx
    have h0 := hHR hx
    have hSum : (∑ y∈R.filter (G.Adj x),|((R.filter (G.Adj y)).card:ℝ)-M|)≤(D:ℝ)*σ := by
      calc
        _≤∑ _y∈R.filter (G.Adj x),σ :=
          sum_le_sum (fun y hy=>hOld y (mem_filter.mp hy).1)
        _≤_ := by
          rw [sum_const,nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hCap x h0) hσ
    rw [hEq] at hx ⊢
    change |((FixedSample.forestHoleRow G R (S\J) x).card:ℝ)-c*((R.filter (G.Adj x)).card:ℝ)|≤_
    refine (lt_of_not_ge (fun hh=>hRows ⟨J,hJS,hJK,x,hx,hh⟩)).le.trans ?_
    linarith only [mul_le_mul_of_nonneg_left hSum hk]
  exact forest_anchored_mean_row_bound H (fun x=>((R.filter (G.Adj x)).card:ℝ))
    (fun x=>((H.filter (G.Adj x)).card:ℝ)) M _ c σ _ hA hH hc
    (fun x hx=>hOld x (hHR hx)) hErr (FixedSample.forest_hole_meanDegree_card G H hH)


end
end JSP960.CriticalQuery.Predictable

