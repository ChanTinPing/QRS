module

public import CriticalQueryTrueResidualSimplePathsNativeFinite
@[expose] public section
namespace JSP960.TerminalDegreeAdaptive.ManySpines
open Finset CriticalQuery CriticalQuery.Predictable CriticalQuery.FixedSample
open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.BookJointSurvival
open scoped Classical
noncomputable section

theorem p3_physical_pool_window {N : ℕ} {g : Graph} (x z : Fin N) (hxz : x≠z)
    (d c τ : ℝ) (B : ℕ) (hd : 0≤d) (hc : 0≤c) (hτ : 0≤τ) (hτ4 : τ≤1/4)
    (hr : (1-τ)*d≤degreeReal (degreePhysicalGraph N g) z ∧
        degreeReal (degreePhysicalGraph N g) z≤(1+τ)*d)
    (hC : ∀ u v : Fin N,u≠v →
      (1-τ)*c≤residualRawTwoWalks (degreePhysicalGraph N g) u v ∧
        residualRawTwoWalks (degreePhysicalGraph N g) u v≤(1+τ)*c)
    (hB : ∀ u v : Fin N,u≠v →
      (hostHits (degreePhysicalGraph N g) u (neighbors (degreePhysicalGraph N g) v)).card≤B)
    (hSmall : 1≤τ*d ∧ 1≤τ*c ∧ (B:ℝ)^2≤τ*(d*c)) :
    (1-6*τ)*(d*c)≤((p3PhysicalSeedPool N g x z).card:ℝ) ∧
      ((p3PhysicalSeedPool N g x z).card:ℝ)≤(1+3*τ)*(d*c) := by
  let G := degreePhysicalGraph N g
  let S := p3PhysicalSeedPool N g x z
  let F := residualSimpleThreeSeedRoster G x z
  have hSF : S⊆F := filter_subset _ _
  have hN : (F\S).card+S.card=F.card := card_sdiff_add_card_eq_card hSF
  have hNc : (((F\S).card:ℕ):ℝ)+(S.card:ℝ)=(F.card:ℝ) := by exact_mod_cast hN
  have hMissing := p3_physical_seed_pool_missing x z hxz B hB
  have hM : ((F\S).card:ℝ)≤2*(B:ℝ)^2 := by exact_mod_cast hMissing
  have hFc : (F.card:ℝ)=residualSimpleThreePaths G x z :=
    residual_simple_seed_roster_card G x z hxz
  have ht : 0≤1-2*τ := by linarith
  have hct : 1≤(1-τ)*c := by
    calc
      1 ≤ τ*c := hSmall.2.1
      _ ≤ (1-τ)*c := mul_le_mul_of_nonneg_right (by linarith) hc
  have hb := residual_simple_three_paths_prefix_bounds G x z hxz
    ((1-τ)*d) ((1+τ)*d) ((1-τ)*c) ((1+τ)*c) hr.1 hr.2 hct
    (mul_nonneg (by linarith) hc) (fun u hu=>hC u x hu)
  rw [←hFc] at hb
  have hLo : ((1-2*τ)*d)*((1-2*τ)*c)≤((1-τ)*d-1)*((1-τ)*c-1) :=
    mul_le_mul (by linarith [hSmall.1]) (by linarith [hSmall.2.1])
      (mul_nonneg ht hc) (by linarith [hSmall.1,mul_nonneg ht hd])
  have hLo' : (1-4*τ)*(d*c)≤(F.card:ℝ) := by
    calc
      _ ≤ ((1-2*τ)*d)*((1-2*τ)*c) := by
        have h := mul_nonneg (sq_nonneg τ) (mul_nonneg hd hc)
        nlinarith only [h]
      _ ≤ _ := hLo.trans hb.1
  have hHi : (F.card:ℝ)≤(1+3*τ)*(d*c) := by
    apply hb.2.trans
    have h := mul_le_mul_of_nonneg_right hτ4 (mul_nonneg hτ (mul_nonneg hd hc))
    have h' := mul_nonneg hτ (mul_nonneg hd hc)
    nlinarith only [h,h']
  exact ⟨by linarith [hNc,hLo',hM,hSmall.2.2],
    (by exact_mod_cast card_le_card hSF : (S.card:ℝ)≤(F.card:ℝ)).trans hHi⟩

end
end JSP960.TerminalDegreeAdaptive.ManySpines

