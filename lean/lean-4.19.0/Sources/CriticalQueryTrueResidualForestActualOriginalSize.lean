module

public import CriticalQueryTrueResidualForestActualOriginalRowPhysical
public import Mathlib.Data.Complex.ExponentialBounds
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V]

private theorem forest_exp_neg_three_halves : (1/5:ℝ)≤Real.exp (-(3/2:ℝ)) := by
  have h0 := Real.exp_pos (3/2:ℝ)
  have he1 : Real.exp 1≤11/4 := Real.exp_one_lt_d9.le.trans (by norm_num)
  have hCube := pow_le_pow_left₀ (Real.exp_nonneg 1) he1 3
  have hId : Real.exp (3/2:ℝ)^2=(Real.exp 1)^3 := by
    rw [pow_two,←Real.exp_add,←Real.exp_nat_mul]
    norm_num
  rw [hId.symm] at hCube
  have hh : Real.exp (3/2:ℝ)≤5 := by
    nlinarith only [hCube,sq_nonneg (Real.exp (3/2:ℝ)-5)]
  rw [Real.exp_neg]
  exact (by norm_num : (1/5:ℝ)=5⁻¹) ▸ inv_anti₀ h0 hh

theorem forest_original_base_size_good
    (G : SimpleGraph V) [DecidableRel G.Adj] (H : Finset V) (k D : ℕ) (hk : k<H.card)
    (hRoom : 2*(D+1)≤H.card-k)
    (hDeg : ∀ x∈H,(H.filter (G.Adj x)).card≤D)
    (R d σ : ℝ) (hR : 1≤R) (hN : (H.card:ℝ)=R^2) (hkU : (k:ℝ)≤2*R)
    (hDU : (D:ℝ)≤2*R) (hd : 0≤d) (hdU : d≤3*R/4)
    (hCorr : ∀ y∈H,|((H.filter (G.Adj y)).card:ℝ)-d|≤σ)
    (hBias : forestHoleSizeCenterBudget (H.card:ℝ) k D σ≤1/40) :
    sliceMean H k (fun S=>if ((residualClosedHole G H S).card:ℝ)<(H.card:ℝ)/8 then (1:ℝ) else 0)≤
      2*Real.exp (-R/131072) := by
  let θ := 1/(2048*R)
  let t := R^2/32
  let f := fun S=>((residualClosedHole G H S).card:ℝ)
  let μ := sliceMean H k f
  let ρ := (k:ℝ)/(H.card:ℝ)
  have hR0 : 0<R := zero_lt_one.trans_le hR
  have hNc : 0<(H.card:ℝ) := by rw [hN]; positivity
  have hθ : 0≤θ := by unfold θ; positivity
  have hρ : 0≤ρ := by unfold ρ; positivity
  have hρU : ρ≤2/R := by
    unfold ρ
    rw [hN]
    exact (div_le_div_of_nonneg_right hkU (sq_nonneg R)).trans_eq (by field_simp; ring)
  have hRd : ρ*d≤3/2 := (mul_le_mul hρU hdU hd (by positivity)).trans_eq (by field_simp; ring)
  have hC : 1/5≤Real.exp (-ρ*d) := forest_exp_neg_three_halves.trans (Real.exp_le_exp.mpr (by linarith only [hRd]))
  have hMean := forest_hole_size_mean_center G H k D hk hRoom hDeg d σ hd hCorr
  change |μ-(H.card:ℝ)*Real.exp (-ρ*d)|≤(H.card:ℝ)*forestHoleSizeCenterBudget (H.card:ℝ) k D σ at hMean
  have hMu : (7/40:ℝ)*(H.card:ℝ)≤μ := by
    have hB := mul_le_mul_of_nonneg_left hBias hNc.le
    have hM := mul_le_mul_of_nonneg_left hC hNc.le
    linarith only [(abs_le.mp hMean).1,hB,hM]
  have hθD : θ*((D:ℝ)+1)≤3/2048 := by
    have hD3 : (D:ℝ)+1≤3*R := by linarith only [hDU,hR]
    exact (mul_le_mul_of_nonneg_left hD3 hθ).trans_eq (by unfold θ; field_simp; ring)
  have hc : θ*((D:ℝ)+1)≤1 := hθD.trans (by norm_num)
  have hTail := forest_hole_size_tail G H k D hk.le hDeg θ t hθ hc
  refine (sliceMean_mono _ _ _ _ ?_).trans (hTail.trans ?_)
  · intro S
    split
    · rename_i hb
      have hdv : t≤|f S-μ| := by
        change f S<(H.card:ℝ)/8 at hb
        have ht : t≤-(f S-μ) := by unfold t; rw [←hN]; linarith only [hMu,hb,hNc]
        exact ht.trans (neg_le_abs _)
      rw [if_pos hdv]
    · split <;> norm_num
  · dsimp only
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul hkU (pow_le_pow_left₀ (by positivity : 0≤θ*((D:ℝ)+1)) hθD 2)
      (sq_nonneg _) (by positivity : 0≤2*R)
    have he : θ*t=R/65536 := by unfold θ t; field_simp; ring
    rw [he]
    linarith only [h,hR0]

#print axioms forest_original_base_size_good
end
end JSP960.CriticalQuery.FixedSample
