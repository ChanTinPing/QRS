module

public import CriticalQueryActualLateNativeHostSpectralGate
public import CriticalQueryTrueResidualForestNativeRingPhysicalTrace
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Filter Finset JSP960.TerminalDegreeAdaptive JSP960.RemovalProcess JSP960.TerminalInvariants
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open JSP960.BookPrivateCavity.SameM JSP960.RemovalTerminalLaw JSP960.CodegreeMomentAssembly
open JSP960.BookSingleSurvival GlobalRankLaw HistoryExpectation
open scoped Topology Classical
noncomputable section

def nativeCyclicTraceBad (n : ℕ) (z : OriginalRank n) : Bool :=
  t4ClassicalBit (¬forestTraceControl univ (terminalSampleHost n z)
    ((n:ℝ)*t4Nominal n) ((n:ℝ)^(-nativeFIFOSpectralEta)))

attribute [local irreducible] physicalCompleteOffers physicalCompleteGraph terminalSampleHost

set_option maxHeartbeats 6000000 in
/-- The numerical sixth-trace excess itself is small on the actual
terminal law. The already-known operator bound alone would not imply
the needed summable trace when the return length is fixed. -/
theorem native_cyclic_trace_gate_small :
    ∀ᶠ n : ℕ in atTop,
      prob (actualRankLaw (physicalCompleteOffers n)) (nativeCyclicTraceBad n)≤
        7*nativeFIFOSpectralC*(n:ℝ)^(-nativeFIFOSpectralEta) := by
  let C := nativeFIFOSpectralC
  let β := nativeFIFOSpectralBeta
  let η := nativeFIFOSpectralEta
  have hC : 0≤C := nativeFIFOSpectralC_pos.le
  have hη : 0<η := nativeFIFOSpectralEta_pos
  have hβm : β≤t4SingleRateExponent := min_le_left _ _
  have hβs : β≤forestT4RateExponent := min_le_right _ _
  have hCr : t4SingleRateC+1≤C := le_max_right _ _
  have hCs : forestSixTraceRateConstant≤C := (le_max_right _ _).trans (le_max_left _ _)
  have hAt := (tendsto_rpow_neg_atTop hη).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [forest_terminal_mean_degree_lower_power,forest_terminal_sample_host_six_power_mean,
    eventually_ge_atTop (1:ℕ),hAt.eventually (eventually_le_nhds (show (0:ℝ)<1/16 by norm_num))]
    with n hm hs hn he
  let D := actualRankLaw (physicalCompleteOffers n)
  let d := (n:ℝ)*t4Nominal n
  let u := C*(n:ℝ)^(-β)
  let a := (n:ℝ)^(-η)
  have hn1 : 1≤(n:ℝ) := by exact_mod_cast hn
  have hn0 : 0<(n:ℝ) := zero_lt_one.trans_le hn1
  have hd : 0<d := mul_pos hn0 (forest_t4_nominal_pos n (by omega))
  have ha : 0<a := by unfold a; positivity
  have hN : 0<((univ:Finset (Fin n)).card:ℝ) := by simpa using hn0
  have hm' : d*(1-u)≤forestTerminalDegreeMean n := by
    have h : (t4SingleRateC+1)*(n:ℝ)^(-t4SingleRateExponent)≤u :=
      mul_le_mul hCr (Real.rpow_le_rpow_of_exponent_le hn1 (neg_le_neg hβm)) (by positivity) hC
    exact (mul_le_mul_of_nonneg_left (sub_le_sub_left h 1) hd.le).trans hm
  have hs' : forestExpect D.outcomes D.weight (fun z=>
      forestClosedSixMass (univ:Finset (Fin n)) (forestAdjMatrix (terminalSampleHost n z)))≤d^6*(1+u) := by
    have h : forestSixTraceRateConstant*(n:ℝ)^(-forestT4RateExponent)≤u :=
      mul_le_mul hCs (Real.rpow_le_rpow_of_exponent_le hn1 (neg_le_neg hβs)) (by positivity) hC
    exact hs.trans (mul_le_mul_of_nonneg_left (add_le_add_right h 1) (by positivity))
  have h := forest_trace_control_fail_mass D.outcomes D.weight (terminalSampleHost n) univ d
    u a hd ha he hN D.weight_nonneg D.total hm' hs'
  have heq : 7*u/a=7*C*(n:ℝ)^(-η) := by
    unfold u a
    rw [div_eq_mul_inv,←Real.rpow_neg hn0.le,neg_neg]
    calc
      _ = 7*C*((n:ℝ)^(-β)*(n:ℝ)^η) := by ring
      _ = _ := by
        rw [←Real.rpow_add hn0]
        congr 3
        unfold β η nativeFIFOSpectralEta
        ring
  rw [heq] at h
  refine le_trans ?_ h
  unfold prob nativeCyclicTraceBad
  apply sum_le_sum
  intro r _
  let good := forestTraceControl univ (terminalSampleHost n r) d a
  change D.weight r*bit (t4ClassicalBit (¬good))≤(if ¬good then D.weight r else 0)
  by_cases hg : good
  · have hb : t4ClassicalBit (¬good)=false := by unfold t4ClassicalBit; simp [hg]
    rw [ite_eq_right (not_not_intro hg),hb]
    simp [bit]
  · have hb : t4ClassicalBit (¬good)=true := (t4ClassicalBit_iff _).mpr hg
    rw [ite_eq_left hg,hb]
    simp [bit]

theorem native_cyclic_trace_gate_extract {n : ℕ} (z : OriginalRank n)
    (h : nativeCyclicTraceBad n z=false) :
    forestTraceControl univ (terminalSampleHost n z) ((n:ℝ)*t4Nominal n)
      ((n:ℝ)^(-nativeFIFOSpectralEta)) := by
  by_contra hn
  exact Bool.false_ne_true (h.symm.trans ((t4ClassicalBit_iff _).mpr hn))

#print axioms native_cyclic_trace_gate_small
end
end JSP960.CriticalQuery.FixedSample
