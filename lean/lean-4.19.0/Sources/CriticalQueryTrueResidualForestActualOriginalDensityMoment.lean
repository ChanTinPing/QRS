module

public import CriticalQueryTrueResidualActualOriginalSampleAverage
public import CriticalQueryTrueResidualForestActualHoleGood
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V]

def forestOriginalSliceDensityError (G : SimpleGraph V) [DecidableRel G.Adj] (R S : Finset V)
    (D K : ℕ) (p E h : ℝ) : ℝ :=
    (|forestPhysicalDensityDrop G R S p|+1+(K:ℝ)*forestPhysicalSwapBudget D p E)/(p*h^2)

theorem forest_original_slice_density_guard (G : SimpleGraph V) [DecidableRel G.Adj]
    (R S : Finset V) (hSR : S⊆R) (D K : ℕ) (p E h : ℝ) (hp : 0<p) (hE : 0≤E) (hh : 0<h)
    (hDeg : ∀ x∈R,(R.filter (G.Adj x)).card≤D)
    (hStar : ∀ z x y,G.Adj z x → G.Adj z y → ¬G.Adj x y)
    (hSize : h≤(residualClosedHole G R S).card)
    (hRows : ¬forestHoleRowsBad G R S K p E) :
    ∀ J⊆S,J.card≤K →
    |forestHoleDensity G (residualClosedHole G R (S\J))-p|≤
      p*forestOriginalSliceDensityError G R S D K p E h := by
  intro J hJS hJK
  have hA : |forestPhysicalDensityDrop G R S p|+1>0 := by positivity
  unfold forestOriginalSliceDensityError
  have he (x : ℝ) : p*(x/(p*h^2))=x/h^2 := by field_simp [hp.ne',hh.ne']; ring
  rw [he]
  exact forest_hole_density_omissions_event G R S hSR D K p E h
    (|forestPhysicalDensityDrop G R S p|+1) hp.le hE hh hA hDeg hStar hSize hRows (by linarith) J hJS hJK

theorem forest_original_slice_density_error_second
    (G : SimpleGraph V) [DecidableRel G.Adj] (R : Finset V) (k D K : ℕ) (hk : k≤R.card)
    (p E h ν μ : ℝ)
    (hν : forestSliceVariance R k (fun S=>forestPhysicalDensityDrop G R S p)≤ν)
    (hμ : |sliceMean R k (fun S=>forestPhysicalDensityDrop G R S p)|≤μ) :
    sliceMean R k (fun S=>(forestOriginalSliceDensityError G R S D K p E h)^2)≤
      (2*(ν+μ^2)+2*(1+(K:ℝ)*forestPhysicalSwapBudget D p E)^2)/(p*h^2)^2 := by
  let f := fun S=>forestPhysicalDensityDrop G R S p
  let C := 1+(K:ℝ)*forestPhysicalSwapBudget D p E
  let H := p*h^2
  have hμ₂ : (sliceMean R k f)^2≤μ^2 := by
    simpa only [sq_abs] using (pow_le_pow_left₀ (abs_nonneg _) hμ 2)
  have h₂ : sliceMean R k (fun S=>(f S)^2)≤ν+μ^2 := by
    change forestSliceVariance R k f≤ν at hν
    rw [forest_slice_variance_expand R k hk f] at hν
    linarith only [hν,hμ₂]
  have h (S : Finset V) : (forestOriginalSliceDensityError G R S D K p E h)^2≤
      (H^2)⁻¹*(2*(f S)^2+2*C^2) := by
    unfold forestOriginalSliceDensityError
    have he : |f S|+1+(K:ℝ)*forestPhysicalSwapBudget D p E=|f S|+C := by unfold C; ring
    change ((|f S|+1+(K:ℝ)*forestPhysicalSwapBudget D p E)/H)^2≤_
    rw [he,div_pow,div_eq_mul_inv,mul_comm]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (sq_nonneg _))
    have hh := sq_nonneg (|f S|-C)
    rw [show (f S)^2=|f S|^2 by rw [sq_abs]]
    nlinarith only [hh]
  refine (sliceMean_mono R k _ _ h).trans ?_
  rw [sliceMean_smul,sliceMean_add,sliceMean_smul,sliceMean_const R k hk]
  have hb := mul_le_mul_of_nonneg_left (add_le_add_right
    (mul_le_mul_of_nonneg_left h₂ (by norm_num : (0:ℝ)≤2)) (2*C^2)) (inv_nonneg.mpr (sq_nonneg H))
  exact hb.trans_eq (by unfold H C; ring)

end
end JSP960.CriticalQuery.FixedSample

