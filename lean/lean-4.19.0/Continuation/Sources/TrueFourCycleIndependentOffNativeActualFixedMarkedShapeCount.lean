module

public import TrueFourCycleIndependentOffNestedActualLiteralRepeat
public import TrueFourCycleIndependentOffShortActualReleaseGuardWidth
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Filter Finset JSP960.TrueFourCycle JSP960.TerminalDegreeAdaptive JSP960.BookPrivateCavity
open JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.IntegerCut
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators Topology
noncomputable section

theorem off_native_fixed_shape_guard_restrict (T : Finset Offer)
    (A B : ℕ→Graph→Prop) (f : Graph→ℝ) (hf : ∀ G,0≤f G)
    (hAB : ∀ i G,A i G→B i G) (k i : ℕ) (G : Graph) :
    guardedHostMean T A f k i G≤guardedHostMean T B f k i G := by
  have hPos : ∀ k i G,0≤guardedHostMean T B f k i G := by
    intro k
    induction k with
    | zero => intro i G; unfold guardedHostMean; split; exact hf G; exact le_rfl
    | succ k ih =>
      intro i G
      unfold guardedHostMean
      split
      · apply div_nonneg (Finset.sum_nonneg (fun t _=>ih _ _)) (Nat.cast_nonneg _)
      · exact le_rfl
  induction k generalizing i G with
  | zero =>
    by_cases h : A i G
    · simp [guardedHostMean,h,hAB _ _ h]
    · simpa only [guardedHostMean,if_neg h] using hPos 0 i G
  | succ k ih =>
    by_cases h : A i G
    · simp only [guardedHostMean,if_pos h,if_pos (hAB _ _ h)]
      exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun t _=>ih _ _)) (Nat.cast_nonneg _)
    · simpa only [guardedHostMean,if_neg h] using hPos (k+1) i G

def offNativeFixedMarkedShapeConstant (l r k : ℕ) : ℝ :=
  let u := l+(r-k)
  3*2^(u+1)*(((u:ℝ)+2)^2+((l+1)*(r+1)*u:ℕ)*((u:ℝ)+2)^3)*2^u

/-- No geometric split is needed when the *total* positive path
length is fixed. The strict combined (injective + repeated) stopped
spread already counts this whole literal roster. A fixed local arm
length with growing common trunk is not covered by this lemma. -/
theorem off_native_actual_fixed_marked_shape_count (l r k : ℕ) (hk : k≤l) :
    ∀ᶠ N : ℕ in atTop,∀ i≤lowerCommonSteps N,∀ d : ℕ,∀ _base : Offer,
    let h := wheelCutDensity N (lowerCommonM₀ N) i
    let u := l+(r-k)
    guardedHostMean (physicalCompleteOffers N) (offShortReleaseGood N)
      (fun G=>((degreeGateNativeMarkedSector N d l r k G).card:ℝ))
      i 0 (physicalCompleteGraph N)≤
      offNativeFixedMarkedShapeConstant l r k*((N:ℝ)*h)*h^u := by
  let a := offShortReleaseCutA
  let c := a/12
  let u := l+(r-k)
  let K : ℝ := 2+2*(u:ℝ)
  have ha : 0<a := by norm_num [a,offShortReleaseCutA,canonicalBFLGamma,canonicalBFLM]
  have hc : 0<c := div_pos ha (by norm_num)
  have hca : 6*c≤a := by unfold c; linarith
  have haε : a≤2*sharedCutEta := by
    norm_num [a,offShortReleaseCutA,canonicalBFLGamma,canonicalBFLM,sharedCutEta]
  have hcm : 6*c≤1/2 := by norm_num [c,a,offShortReleaseCutA,canonicalBFLGamma,canonicalBFLM]
  have hNcast : Tendsto (fun n : ℕ=>(n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [degree_gate_combined_sector_guarded_mean hc hca (hca.trans haε) hcm K,
    hNcast.eventually (degree_gate_actual_temporal_numbers ha),
    (Real.tendsto_log_atTop.comp hNcast).eventually_ge_atTop 1,
    eventually_ge_atTop (12:ℕ)] with N hCount hNum hLog hN
  intro i hi d base h u'
  let L := degreeGateRowRounded (N:ℝ) a h
  let H : ℝ := 2^(u+1)*(((u:ℝ)+2)^2+((l+1)*(r+1)*u:ℕ)*((u:ℝ)+2)^3)
  have hK : 0≤K := by unfold K; positivity
  have hWin : 2+2*(u:ℝ)≤K*(Real.log (N:ℝ))^2 := by
    change K≤K*(Real.log (N:ℝ))^2
    change (1:ℝ)≤Real.log (N:ℝ) at hLog
    exact le_mul_of_one_le_right hK (by nlinarith [sq_nonneg (Real.log (N:ℝ)-1)])
  have hn1 : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  have hh := wheel_integerCut_corridor hN (show 0≤sharedCutEta by norm_num [sharedCutEta])
    (show sharedCutEta≤1/2 by norm_num [sharedCutEta]) i hi
  have hlo : (N:ℝ)^a≤h := (Real.rpow_le_rpow_of_exponent_le hn1 haε).trans hh.2.2.1
  obtain ⟨hL,hHL,hLu,_,_,_,_,_,_,_⟩ := hNum h hlo hh.2.2.2
  have hh' : 0<h := (Real.rpow_pos_of_pos (by linarith) a).trans_le hlo
  let p := degreeAuxMass N i/degreeAuxMass N 0
  have hp : (N:ℝ)*p^2≤L := (degree_gate_density_physical_prefix N i).symm ▸ hHL
  have hBound := hCount i hi l r k hk hWin L hL hp
  have hThree : 1+2*(N:ℝ)^(-c)≤3 := by
    have h := Real.rpow_le_rpow_of_exponent_le hn1 (show -c≤0 by linarith)
    rw [Real.rpow_zero] at h
    linarith
  have hDensity : (N:ℝ)^2*p^2=(N:ℝ)*h := by
    rw [show h=wheelCutDensity N (lowerCommonM₀ N) i by rfl,degree_gate_density_physical_prefix]
    unfold p
    ring
  refine (off_native_fixed_shape_guard_restrict (physicalCompleteOffers N)
    (offShortReleaseGood N) (t4ActualGood N a)
    (fun G=>((degreeGateNativeMarkedSector N d l r k G).card:ℝ)) (fun _=>by positivity)
    (fun _ _ hg=>hg.2.1) i 0 (physicalCompleteGraph N)).trans ?_
  refine (off_fresh_short_guarded_host_mono_at_terminal (physicalCompleteOffers N) (t4ActualGood N a)
    _ (fun G=>((degreeGateMarkedSectorImage N (physicalCompleteOffers N) G l r k).card:ℝ))
    0 i (physicalCompleteGraph N) (fun G _=>by
      change ((degreeGateNativeMarkedSector N d l r k G).card:ℝ) ≤
        ((degreeGateMarkedSectorImage N (physicalCompleteOffers N) G l r k).card:ℝ)
      exact_mod_cast Finset.card_le_card (degree_gate_native_marked_sector_subset N d l r k G base))).trans ?_
  refine hBound.trans ?_
  change H*((1+2*(N:ℝ)^(-c))*(N:ℝ)^2*p^2*(L:ℝ)^u)≤_
  rw [mul_assoc (1+2*(N:ℝ)^(-c)) ((N:ℝ)^2) (p^2),hDensity]
  calc
    _ ≤ H*(3*((N:ℝ)*h)*(2*h)^u) := by
      apply mul_le_mul_of_nonneg_left _ (by unfold H; positivity)
      exact mul_le_mul (mul_le_mul_of_nonneg_right hThree (by positivity))
        (pow_le_pow_left₀ (Nat.cast_nonneg _) hLu _) (by positivity) (by positivity)
    _ = _ := by unfold offNativeFixedMarkedShapeConstant H; rw [mul_pow]; ring

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
