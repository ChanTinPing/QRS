module

public import TrueFourCycleIndependentOffShortSoleAliasActualFreshRootNameError
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Filter JSP960.TrueFourCycle JSP960.TerminalDegreeAdaptive JSP960.BookPrivateCavity
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.IntegerCut
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators Topology
noncomputable section

/-- Width of the complete positive pair keys under their true
unsigned fork mass. The compatible list is enlarged to the real
backward roster only for this nonnegative upper bound. -/
theorem off_short_fresh_actual_key_mass_stopped (L a b : ℕ) :
    ∀ᶠ N : ℕ in atTop,∀ i≤lowerCommonSteps N,∀ (d B : ℕ) (base : Offer) (shared : Bool),
    let h := wheelCutDensity N (lowerCommonM₀ N) i
    let S := degreeGateNormHorizon h
    let J := offShortReleaseCutoff L N
    J<d →
    guardedHostMean (physicalCompleteOffers N) (offShortReleaseGood N)
      (fun G=>∑ e : CutEdge G,∑ k∈(range J).filter (fun k=>B≤k ∧ k+1+a+b≤J),
        ((offShortFreshActualFixedRootKeys N d k a b L B G base shared e).card:ℝ)*
          degreeGateForkMass h a b (k+1) 1)
      i 0 (physicalCompleteGraph N) ≤
        18*Real.exp 2*((a+b).choose a:ℝ)*S^(1+a+b)*((N:ℝ)*h) := by
  have hv : 0<offShortReleaseV := off_short_release_exponents.1
  have hv5 : 5*offShortReleaseV<offDeepGamma := by
    norm_num [offShortReleaseV,offDeepEta,offDeepGamma,offDeepM]
  filter_upwards [off_short_fresh_actual_positive_key_card_eq L,
    off_short_actual_fresh_positive_ports_stopped a b,off_fresh_short_deep_gradient_parameters hv hv5,
    eventually_ge_atTop (12:ℕ)] with N hKey hPorts hNum hN
  intro i hi d B base shared h S J hd
  let ζ := offShortReleaseStripe N i
  let A := ((a+b).choose a:ℝ)*h⁻¹^(1+a+b)*S^(1+a+b)*((3*Real.exp 2)*h)
  let P (G : Graph) := (offShortFreshActualUnmarkedPorts N d L a b G base shared).card
  have hi' : i≤actualCut offDeepEta N := by
    have hiCut := hi
    norm_num [lowerCommonSteps,sharedCutEta,offDeepEta] at hiCut ⊢
    exact hiCut
  have hEq : sharedBFLD N i=h := by
    change sharedBFLD N i=wheelCutDensity N (lowerCommonM₀ N) i
    rw [lowerCommonM₀_matches_completeMass,wheel_completeMass_choose]
    rfl
  obtain ⟨hX,hSX,hh,hInv,_,_,hJet⟩ := hNum i hi'
  rw [hEq] at hh hInv hSX
  have hh' : 0<h := by linarith
  have hS : 0≤S := (degree_gate_normal_horizon_pos h hh').le
  have hζ : 0≤ζ := (div_nonneg (by norm_num) hh'.le).trans hInv
  have hζS : ζ*S≤1 := by
    let X := (N:ℝ)^offShortReleaseV
    have hX4 : X≤X^5 := by
      simpa only [pow_one] using pow_le_pow_right₀ hX (show 1≤5 by decide)
    have hw := mul_le_mul_of_nonneg_right hX4 hζ
    have hs := mul_le_mul_of_nonneg_left hSX hζ
    change 3200*X^2*(1000*X^3*ζ)≤1 at hJet
    change ζ*S≤ζ*X at hs
    linarith only [hJet,hw,hs]
  have hSlog : 2*S=Real.log (1+2*h) := by unfold S degreeGateNormHorizon; ring
  have hA : 0≤A := by unfold A; positivity
  refine (off_fresh_short_guarded_host_mono_at_terminal (physicalCompleteOffers N)
    (offShortReleaseGood N) _ (fun G=>A*(P G:ℝ)) 0 i (physicalCompleteGraph N)
    (fun G hg=>?_)).trans ?_
  · have hg' : offShortReleaseGood N i G := by simpa using hg
    let T := liveProposals (physicalCompleteOffers N) G
    let hw : ∀ τ∈T,Eligible G τ := fun _ ht=>(Finset.mem_filter.mp ht).2
    let B₀ := offShortTrueIncidenceMatrix G T hw h
    let ports (f : CutEdge G) := offShortFreshActualPortsAtPivot N d L a b G base shared f
    let F (k : ℕ) := degreeGateForkMass h a b (k+1) 1
    have hF (k : ℕ) : 0≤F k := degree_gate_fork_mass_pos h hh' a b (k+1)
    have hCard (e : CutEdge G) (k : ℕ) (hk : k∈(range J).filter (fun k=>B≤k ∧ k+1+a+b≤J)) :
        ((offShortFreshActualFixedRootKeys N d k a b L B G base shared e).card:ℝ)≤
        ∑ f : CutEdge G,(ports f).card*(h^k*((B₀^k) e f)) := by
      obtain ⟨_,hRange⟩ := Finset.mem_filter.mp hk
      rw [hKey i hi G hg' d B a b k base shared e hRange.1 hRange.2 hd]
      unfold offShortFreshActualCompatibleWordFibre
      simp only [Finset.card_sigma,Nat.cast_sum]
      apply Finset.sum_le_sum
      intro f _
      rw [←nsmul_eq_mul,←Finset.sum_const]
      apply Finset.sum_le_sum
      intro p hp
      let s : OffFreshBackwardState G := (f,offNativePairFootprint f.val p.2.1 p.2.2)
      have hBound :
          (((offShortTrueBackToRoot hw e k s).filter
              (fun R=>∀ j,¬offFreshActualBadLabelAt s R j)).card:ℝ)≤
          ((offShortTrueBackToRoot hw e k s).card:ℝ) := by exact_mod_cast Finset.card_filter_le _ _
      refine hBound.trans_eq ?_
      unfold B₀
      rw [←off_short_actual_operator_as_incidence_power G T hw h f k e,
        ←off_short_true_back_to_root_card_at_original_root hw h e s k]
      rw [←mul_assoc,←mul_pow,mul_inv_cancel₀ hh'.ne',one_pow,one_mul]
    have hEntry (e f : CutEdge G) : 0≤B₀ e f := by
      unfold B₀ offShortTrueIncidenceMatrix
      apply mul_nonneg (inv_nonneg.mpr hh'.le)
      exact Finset.sum_nonneg (fun τ _=>by split <;> norm_num)
    have hPow : ∀ k e f,0≤(B₀^k) e f := by
      intro k
      induction k with
      | zero => intro e f; rw [pow_zero,Matrix.one_apply]; split <;> norm_num
      | succ k ih =>
        intro e f
        rw [pow_succ',Matrix.mul_apply]
        exact Finset.sum_nonneg fun j _=>mul_nonneg (hEntry e j) (ih j f)
    calc
      _ ≤ ∑ e : CutEdge G,∑ k∈(range J).filter (fun k=>B≤k ∧ k+1+a+b≤J),
        (∑ f : CutEdge G,(ports f).card*(h^k*((B₀^k) e f)))*F k := by
        exact Finset.sum_le_sum fun e _=>Finset.sum_le_sum fun k hk=>
          mul_le_mul_of_nonneg_right (hCard e k hk) (hF k)
      _ ≤ ∑ e : CutEdge G,∑ k∈range J,
        (∑ f : CutEdge G,(ports f).card*(h^k*((B₀^k) e f)))*F k := by
        apply Finset.sum_le_sum
        intro e _
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        intro k _ _
        exact mul_nonneg (Finset.sum_nonneg fun f _=>mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (pow_nonneg hh'.le k) (hPow k e f))) (hF k)
      _ = ∑ f : CutEdge G,(ports f).card*(∑ k∈range J,
          (h^k*F k)*(∑ e : CutEdge G,(B₀^k) e f)) := by
        simp only [Finset.sum_mul,Finset.mul_sum]
        rw [Finset.sum_comm]
        conv_rhs => rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro k _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro f _
        apply Finset.sum_congr rfl
        intro e _
        ring
      _ ≤ _ := by
        dsimp only [P]
        rw [←off_short_fresh_ports_sum_pivot N d L a b G base shared]
        rw [Nat.cast_sum,Finset.mul_sum]
        apply Finset.sum_le_sum
        intro f _
        rw [mul_comm A]
        exact mul_le_mul_of_nonneg_left
          (off_short_true_port_signed_mass_cap_unsigned G T hw h ζ a b J f
            hh hζ hζS hSlog (off_short_release_actual_trunk_row hN i G hg')
            (fun k e=>hPow k e f)) (by positivity)
  · rw [guardedHostMean_mul]
    refine (mul_le_mul_of_nonneg_left (hPorts i hi d L base shared) hA).trans_eq ?_
    have hInv' : h⁻¹^(1+a+b)*h^(1+a+b)=1 := by rw [←mul_pow,inv_mul_cancel₀ hh'.ne',one_pow]
    unfold A
    calc
      _ = (18*Real.exp 2*((a+b).choose a:ℝ)*S^(1+a+b)*((N:ℝ)*h))*
          (h⁻¹^(1+a+b)*h^(1+a+b)) := by ring
      _ = _ := by rw [hInv',mul_one]

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
