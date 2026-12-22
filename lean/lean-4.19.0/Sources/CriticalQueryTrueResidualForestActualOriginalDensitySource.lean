module

public import CriticalQueryTrueResidualForestActualOriginalDensityEnergy
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V]

theorem forest_original_density_physical_source_energy
    (G : SimpleGraph V) [DecidableRel G.Adj] (H : Finset V)
    (k D B K : ℕ) (hk : k<H.card)
    (hDeg : ∀ x∈H,(H.filter (G.Adj x)).card≤D)
    (hB : ∀ x∈H,∀ y∈H,x≠y → (H.filter (fun z=>G.Adj x z∧G.Adj y z)).card≤B)
    (hSmall : 2*(2*D+2)≤H.card-k)
    (hStar : ∀ z x y,G.Adj z x → G.Adj z y → ¬G.Adj x y)
    (R p d E β h U : ℝ)
    (hR : 4≤R) (hN : (H.card:ℝ)=R^2) (hkU : (k:ℝ)≤2*R) (hDU : (D:ℝ)≤2*R)
    (hpL : 1/(2*R)≤p) (hpU : p≤2/R) (hd : d=p*(H.card:ℝ)) (hdU : d≤2*R)
    (hE : 0≤E) (hEU : E≤R) (hβ : 0≤β) (hh : R^2/8≤h)
    (hMass : ∑ x∈H,∑ y∈H,forestAdjMatrix G x y=(H.card:ℝ)*d)
    (hU : ∑ x∈H,((∑ y∈H,forestAdjMatrix G x y)-d)^2≤U)
    (hRows : sliceMean H k (fun S=>if ForestGoodHoleRows G H S p E then 0 else 1)≤β) :
    R*sliceMean H k (fun S=>(forestOriginalSliceDensityError G H S D K p E h)^2)≤
      10^13*(((E+4)/R)^2+β+((B:ℝ)+1)^2/R+U^2/R^7+(1+(K:ℝ))^2/R) := by
  let M := forestPhysicalMeanBudget G H k D B p d
  let V₀ := forestPhysicalVarianceBudget H.card k D p E β
  let W := forestPhysicalSwapBudget D p E
  let Q := ∑ x∈H,((∑ y∈H,forestAdjMatrix G x y)-d)^2
  have hR1 : 1≤R := by linarith only [hR]
  have hR0 : 0<R := zero_lt_one.trans_le hR1
  have hp : 0≤p := (by positivity : 0≤1/(2*R)).trans hpL
  have hd0 : 0≤d := hd.symm ▸ mul_nonneg hp (Nat.cast_nonneg _)
  have hQ : 0≤Q := sum_nonneg (fun _ _=>sq_nonneg _)
  have hU0 : 0≤U := hQ.trans hU
  have hNk : 0<(H.card:ℝ)-k := sub_pos.mpr (by exact_mod_cast hk)
  have hM : 0≤M := by unfold M forestPhysicalMeanBudget; dsimp only; positivity
  have hV : 0≤V₀ := by unfold V₀ forestPhysicalVarianceBudget; dsimp only; positivity
  have hW : 0≤W := by unfold W forestPhysicalSwapBudget; dsimp only; positivity
  have hV' : V₀≤144*R^3*(E+4)^2+18432*R^5*β := by
    unfold V₀ forestPhysicalVarianceBudget forestPhysicalSwapBudget
    dsimp only
    rw [hN]
    exact forest_original_hole_variance_scale R k D p E β hR1 hkU (Nat.cast_nonneg _) hDU hp hpU hE hβ
  have hM' : M≤4500*((B:ℝ)+1)*R^2+20*U/R := by
    have hhM := forest_original_hole_mean_scale R k D B p d Q hR (Nat.cast_nonneg _) hkU
      (Nat.cast_nonneg _) hDU (Nat.cast_nonneg _) hpU hd0 hdU hQ
    dsimp only at hhM
    have he : M=p*R^2+((k:ℝ)*(2*((2*(D:ℝ)+2)/(R^2-k))^2+
        (2*(D:ℝ)+2)*k/(R^2*(R^2-k)))+((k:ℝ)/R^2)*((B:ℝ)+2))*(2*R^2*d)+
      (2*((k:ℝ)/R^2)+((D:ℝ)+d)*((k:ℝ)/R^2)^2)*Q := by
      unfold M forestPhysicalMeanBudget
      dsimp only
      rw [hN]
      push_cast
      rfl
    rw [he]
    exact hhM.trans (add_le_add_right
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hU (by norm_num)) hR0.le) _)
  have hW' : W≤30*R^2 := by
    let c := (D:ℝ)+1
    have hc : c≤3*R := by unfold c; linarith only [hDU,hR1]
    have hc0 : 0≤c := by unfold c; positivity
    have hcc := pow_le_pow_left₀ hc0 hc 2
    have he := mul_le_mul hc hEU hE (by positivity : 0≤3*R)
    have hP := mul_le_mul hpU hcc (sq_nonneg _) (by positivity : 0≤2/R)
    have he' : 2/R*(3*R)^2=18*R := by field_simp; ring
    rw [he'] at hP
    change 2*c*E+2*c+p*c^2≤_
    nlinarith only [he,hc,hP,mul_le_mul_of_nonneg_right hR1 hR0.le]
  have h0 := forest_original_density_second_from_physical_rows G H k D B K hk hDeg hB hSmall hStar
    p d E β h hp hE hd hMass hRows
  exact (mul_le_mul_of_nonneg_left h0 hR0.le).trans
    (forest_original_density_source_energy_scale R p h E β B U K M V₀ W hR1 hpL hh hβ
      (Nat.cast_nonneg _) hM hM' hV hV' hW hW')

#print axioms forest_original_density_physical_source_energy
end
end JSP960.CriticalQuery.FixedSample
