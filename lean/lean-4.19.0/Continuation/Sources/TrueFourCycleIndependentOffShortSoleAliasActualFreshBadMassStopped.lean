module

public import TrueFourCycleIndependentOffShortSoleAliasActualFreshPortBadBank
public import TrueFourCycleIndependentOffShortLocalPortPhysicalCardCap
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Filter JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.TerminalDegreeAdaptive
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators Topology
noncomputable section

/-- An unmarked local port is genuinely represented in the one-birth
local native sector. The positive support cap is independent of the
representative fresh name. -/
theorem off_short_fresh_actual_unmarked_port_cap
    (N d L a b : ℕ) (G : Graph) (base : Offer) (shared : Bool)
    (p : Edge×(DegreeGateWord×DegreeGateWord))
    (hp : p∈offShortFreshActualUnmarkedPorts N d L a b G base shared) :
    (offNativePairFootprint p.1 p.2.1 p.2.2).card+offShortReleaseCutoff L N≤
      offShortReleaseOldCap L N := by
  obtain ⟨z,hz,hpz⟩ := Finset.mem_image.mp hp
  obtain ⟨w,hw,hz'⟩ := Finset.mem_map.mp hz
  have hz'' : w.val=z := hz'
  subst z
  have hw' := (Finset.mem_filter.mp hw).2
  rw [←hpz]
  exact off_short_release_actual_old_cap N d L G base a b hw'.2.1 hw'.2.2.1
    ⟨w.val, by simpa only [zero_add, Nat.add_comm 1 a, Nat.add_comm 1 b] using w.property⟩

def offShortFreshActualBadClockMass
    (N d L a b : ℕ) (G : Graph) (base : Offer) (shared : Bool) (h : ℝ) : ℝ :=
  let T := liveProposals (physicalCompleteOffers N) G
  let hw : ∀ τ∈T,Eligible G τ := fun _ ht=>(mem_filter.mp ht).2
  let J := offShortReleaseCutoff L N
  let q := degreeGateModelQ h 1
  ∑ f : CutEdge G,∑ p∈offShortFreshActualPortsAtPivot N d L a b G base shared f,
    let s : OffFreshBackwardState G := (f,offNativePairFootprint f.val p.2.1 p.2.2)
    (h*q)*(∑ k∈range (J+1),((offShortFreshActualPortBadBank hw s k).card:ℝ)*
      degreeGateForkMass h a b (k+1) 1)

/-- First-old payment under the exact same good accepted law and
unmarked local roster as the signed main term. -/
theorem off_short_fresh_actual_bad_mass_stopped (a b : ℕ) :
    ∀ᶠ N : ℕ in atTop,∀ i≤lowerCommonSteps N,
    ∀ (d L : ℕ) (base : Offer) (shared : Bool),
    let h := wheelCutDensity N (lowerCommonM₀ N) i
    let δ := (N:ℝ)^(-offDeepA)
    let S := degreeGateNormHorizon h
    let q := degreeGateModelQ h 1
    let M := offShortReleaseOldCap L N
    1≤h → δ≤1 → 2*δ*S≤1 →
    guardedHostMean (physicalCompleteOffers N) (offShortReleaseGood N)
      (fun G=>offShortFreshActualBadClockMass N d L a b G base shared h)
      i 0 (physicalCompleteGraph N)≤
        6*q*((N:ℝ)*h)*((a+b).choose a:ℝ)*S^(1+a+b)*((12*Real.exp 1)*(M:ℝ)*S) := by
  filter_upwards [off_short_actual_fresh_positive_ports_stopped a b] with N hPorts
  intro i hi d L base shared h δ S q M hh hδ hδS
  have hp : 0<h := by linarith
  have hS : 0≤S := (degree_gate_normal_horizon_pos h hp).le
  have hq : 0≤q := by unfold q degreeGateModelQ; positivity
  let K := (h*q)*((((a+b).choose a:ℝ)*h⁻¹^(1+a+b)*S^(1+a+b))*((12*Real.exp 1)*(M:ℝ)*S))
  have hK : 0≤K := by unfold K; positivity
  refine (off_fresh_short_guarded_host_mono_at_terminal (physicalCompleteOffers N)
    (offShortReleaseGood N) _ (fun G=>K*((offShortFreshActualUnmarkedPorts N d L a b G base shared).card:ℝ))
    0 i (physicalCompleteGraph N) ?_).trans ?_
  · intro G hg
    have hG : offShortReleaseGood N i G := by simpa using hg
    let J := offShortReleaseCutoff L N
    dsimp only [offShortFreshActualBadClockMass]
    rw [←off_short_fresh_ports_sum_pivot N d L a b G base shared,Nat.cast_sum,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro f _
    rw [mul_comm K,←nsmul_eq_mul,←Finset.sum_const]
    apply Finset.sum_le_sum
    intro p hpP
    have h0 := (Finset.mem_filter.mp hpP).1
    have hpivot := (Finset.mem_filter.mp hpP).2
    let s : OffFreshBackwardState G := (f,offNativePairFootprint f.val p.2.1 p.2.2)
    have hCap : s.2.card+J≤M := by
      simpa only [s,←hpivot] using off_short_fresh_actual_unmarked_port_cap N d L a b G base shared p h0
    have hClock : 2*S=Real.log (1+2*h) := by unfold S degreeGateNormHorizon; ring
    exact mul_le_mul_of_nonneg_left
      (off_short_fresh_actual_port_bad_bank_payment N i M J a b G hG.1 s hCap
        hh hδ hδS hClock) (mul_nonneg hp.le hq)
  · rw [guardedHostMean_mul]
    refine (mul_le_mul_of_nonneg_left (hPorts i hi d L base shared) hK).trans_eq ?_
    have hCancel : h⁻¹^(1+a+b)*h^(1+a+b)=1 := by
      rw [←mul_pow,inv_mul_cancel₀ hp.ne',one_pow]
    unfold K
    calc
      _ = (6*q*((N:ℝ)*h)*((a+b).choose a:ℝ)*S^(1+a+b)*((12*Real.exp 1)*(M:ℝ)*S))*
            (h⁻¹^(1+a+b)*h^(1+a+b)) := by ring
      _ = _ := by rw [hCancel,mul_one]

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
