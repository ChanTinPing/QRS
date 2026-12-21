module

public import TrueFourCycleIndependentOffShortSoleAliasActualFreshRemovedColumn
public import TrueFourCycleIndependentOffShortSoleAliasActualFreshKernelTail
public import TrueFourCycleIndependentOffShortActualFixedRelease
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Filter Set JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.TerminalDegreeAdaptive
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators Topology
noncomputable section

/-- Stopped compatible-minus-relaxed debt on the actual fresh
rectangle. Head/upper and bad clock mass use the same unmarked port
measure; the factor h for restored names is included once. -/
theorem off_short_fresh_actual_relaxation_stopped (L a b B : ℕ) (ha : a≤L) (hb : b≤L) :
    ∀ᶠ N : ℕ in atTop,∀ i≤lowerCommonSteps N,
    ∀ (d : ℕ) (base : Offer) (shared : Bool),
    let h := wheelCutDensity N (lowerCommonM₀ N) i
    let S := degreeGateNormHorizon h
    let q := degreeGateModelQ h 1
    let ζ := offShortReleaseStripe N i
    let δ := (N:ℝ)^(-offDeepA)
    let J := offShortReleaseCutoff L N
    J<d → 1≤h → 0≤ζ → ζ*S≤1 → δ≤1 → 2*δ*S≤1 →
    guardedHostMean (physicalCompleteOffers N) (offShortReleaseGood N)
      (fun G=>∑ e : CutEdge G,
        |offShortFreshActualRestoredRoot N d L B a b G base shared h e-
          offShortFreshActualRelaxedRoot N d L a b J G base shared h e|)
      i 0 (physicalCompleteGraph N) ≤
      6*q*((N:ℝ)*h)*((a+b).choose a:ℝ)*S^(1+a+b)*
        offShortReleaseRelaxationPrice B L N h ζ := by
  filter_upwards [off_short_fresh_actual_relaxation_root_le L,
    off_short_fresh_actual_bad_mass_stopped a b,off_short_actual_fresh_positive_ports_stopped a b,
    eventually_ge_atTop (12:ℕ)] with N hRoots hBad hPorts hN
  intro i hi d base shared h S q ζ δ J hd hh hζ hSmall hδ hδS
  let D := (B:ℝ)*(max 1 (S*(2*(1+ζ))))^B+(2:ℝ)⁻¹^(J-2*L)*(9*Real.exp 4)*h^2
  let U := q*((a+b).choose a:ℝ)*S^(1+a+b)
  let R := h*(U*h⁻¹^(1+a+b)*D)
  have hp : 0<h := by linarith
  have hS : 0≤S := (degree_gate_normal_horizon_pos h hp).le
  have hq : 0≤q := by unfold q degreeGateModelQ; positivity
  have hR : 0≤R := by unfold R U D; positivity
  have hClock : 2*S=Real.log (1+2*h) := by unfold S degreeGateNormHorizon; ring
  let A (G : Graph) := offShortFreshActualUnmarkedPorts N d L a b G base shared
  refine (off_fresh_short_guarded_host_mono_at_terminal (physicalCompleteOffers N)
    (offShortReleaseGood N) _ (fun G=>R*(A G).card+offShortFreshActualBadClockMass
      N d L a b G base shared h) 0 i (physicalCompleteGraph N) ?_).trans ?_
  · intro G hg
    have hG : offShortReleaseGood N i G := by simpa using hg
    let T := liveProposals (physicalCompleteOffers N) G
    let hw : ∀ τ∈T,Eligible G τ := fun _ ht=>(mem_filter.mp ht).2
    let C (e f : CutEdge G) (p : Edge × (DegreeGateWord × DegreeGateWord)) :=
      let s : OffFreshBackwardState G := (f,offNativePairFootprint f.val p.2.1 p.2.2)
      ∑ k∈range J,((offShortFreshActualRemovedWords hw e s J B a b k).card:ℝ)*
        (h*(q*degreeGateForkMass h a b (k+1) 1))
    let P (f : CutEdge G) := offShortFreshActualPortsAtPivot N d L a b G base shared f
    calc
      _ ≤ ∑ e : CutEdge G,∑ f : CutEdge G,∑ p∈P f,C e f p :=
        Finset.sum_le_sum fun e _=>hRoots i hi G hG d B a b base shared e h hd hp hq
      _ = ∑ f : CutEdge G,∑ p∈P f,∑ e : CutEdge G,C e f p := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun _ _=>Finset.sum_comm)
      _ ≤ _ := by
        dsimp only [A, offShortFreshActualBadClockMass]
        rw [←off_short_fresh_ports_sum_pivot N d L a b G base shared,Nat.cast_sum,Finset.mul_sum,
          ←Finset.sum_add_distrib]
        apply Finset.sum_le_sum
        intro f _
        rw [mul_comm R,←nsmul_eq_mul,←Finset.sum_const,←Finset.sum_add_distrib]
        apply Finset.sum_le_sum
        intro p _
        let s : OffFreshBackwardState G := (f,offNativePairFootprint f.val p.2.1 p.2.2)
        refine (off_short_fresh_actual_removed_column N B L J a b G ha hb h ζ hh hζ hSmall
          hClock hq (off_short_release_actual_trunk_row hN i G hG) s).trans_eq ?_
        dsimp only [R,U,D]
        ring
  · rw [degree_gate_guarded_mean_add,guardedHostMean_mul]
    refine (add_le_add (mul_le_mul_of_nonneg_left (hPorts i hi d L base shared) hR)
      (hBad i hi d L base shared hh hδ hδS)).trans_eq ?_
    have hCancel : h⁻¹^(1+a+b)*h^(1+a+b)=1 := by
      rw [←mul_pow,inv_mul_cancel₀ hp.ne',one_pow]
    unfold R U offShortReleaseRelaxationPrice
    calc
      _ = (6*q*((N:ℝ)*h)*((a+b).choose a:ℝ)*S^(1+a+b)*D)*
            (h⁻¹^(1+a+b)*h^(1+a+b))+
          6*q*((N:ℝ)*h)*((a+b).choose a:ℝ)*S^(1+a+b)*
            ((12*Real.exp 1)*(offShortReleaseOldCap L N:ℝ)*S) := by ring
      _ = _ := by rw [hCancel,mul_one]; unfold D; ring

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
