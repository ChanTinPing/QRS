module

public import CriticalQueryActualLateNativeMarkerPower
@[expose] public section

/-! Entire exact-marker probability budget tends to zero on the
actual host corridor under an explicit population degree-energy
input and good count calendar. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Filter
open scoped Topology
noncomputable section

theorem native_exact_marker_budget_power_tail
    (a : ℝ) (ha : (2/3:ℝ)≤a) (ha' : a<4/5) (s depth radius : ℕ) :
    ∃ σ τ ε : ℝ,0<σ ∧ 0<τ ∧ 0<ε ∧
      ∀ᶠ n : ℕ in atTop,∀ z : OriginalRank n,
      ∀ W : FixedRawHostWindow (terminalSampleHost n z),
      ∀ K U J : ℕ, ∀ E δ : ℝ,
      let G := terminalSampleHost n z
      let R := Real.sqrt (n:ℝ)
      let D := FixedRawHostWindow.mean G
      let q := D/((n:ℝ)-1)
      let β := ((W.cap*U:ℕ):ℝ)*W.B/D
      1≤E → 0≤δ → δ≤1/√R →
      R/2≤D → D≤R → (W.Δ:ℝ)≤2*R → W.K=K →
      (euclid (fun x=>degreeReal G x-D))^2≤E^2*R^3 →
      (W.B:ℝ)≤(n:ℝ)^σ → (W.cap:ℝ)≤(n:ℝ)^σ → E≤(n:ℝ)^σ →
      (K:ℝ)≤R^a → (U:ℝ)≤R^(a/2+ε) → (J:ℝ)≤R^(2*a-1+ε) →
      canonicalFullMarkerBudget G W K U J s depth radius q δ β≤6*R^(-τ) := by
  obtain ⟨ε,τ,hε,hτ,hGap⟩ := late_surplus_power_has_margin a ha'
  obtain ⟨σ,hσ,hPol⟩ := native_marker_tiny_powers s depth radius (ε/2) (half_pos hε)
  refine ⟨σ,τ,ε,hσ,hτ,hε,?_⟩
  filter_upwards [eventually_ge_atTop (4:ℕ),hPol] with n hn hPol
  intro z W K U J E δ
  dsimp only
  intro hE hδ0 hδ hDL hDU hΔ hK hEnergy hB hCap hEA hT hU hJ
  let G := terminalSampleHost n z
  let R := Real.sqrt (n:ℝ)
  let D := FixedRawHostWindow.mean G
  let q := D/((n:ℝ)-1)
  let β := ((W.cap*U:ℕ):ℝ)*W.B/D
  let H := nativeMarkerScale W.B W.cap E s depth radius
  have hn4 : (4:ℝ)≤n := by exact_mod_cast hn
  have hN0 : 0<(n:ℝ) := by linarith
  have hR : 2≤R := by
    have hh := Real.sqrt_le_sqrt hn4
    have hs : Real.sqrt (4:ℝ)=2 := by
      convert Real.sqrt_sq (show (0:ℝ)≤2 by norm_num) using 1; norm_num
    rwa [hs] at hh
  have hN : (Fintype.card (Fin n):ℝ)=R^2 := by
    rw [Fintype.card_fin]
    exact (Real.sq_sqrt hN0.le).symm
  have hRH : 1≤R := by linarith
  letI : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  have hBudget := native_exact_marker_budget_from_population_energy G W R E δ K U J s depth radius
    hR hE hδ0 hδ hN hDL hDU hΔ hK hEnergy
  have hE0 : 0≤E := by linarith
  have hScale : 100*H^4≤R^ε := by
    have h := hPol W.B W.cap E (Nat.cast_nonneg _) (Nat.cast_nonneg _) hE0 hB hCap hEA
    have hh : R^ε=(n:ℝ)^(ε/2) := by
      unfold R
      rw [Real.sqrt_eq_rpow,←Real.rpow_mul hN0.le]
      congr 1
      ring
    exact h.trans_eq hh.symm
  have hP := late_surplus_macro_power_upper R K U J (100*H^4) a ε hRH ha hε.le
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by positivity) hT hU hJ hScale
  have hFinal := hP.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hRH hGap) (by norm_num : (0:ℝ)≤6))
  simpa only [Fintype.card_fin] using hBudget.trans hFinal

#print axioms native_exact_marker_budget_power_tail
end
end JSP960.CriticalQuery.FixedSample
