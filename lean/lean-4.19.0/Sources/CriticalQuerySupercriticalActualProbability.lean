module

public import CriticalQuerySupercriticalActualHost
@[expose] public section

/-! Actual original deletion law: the exceptional terminal host mass
in the supercritical support separation tends to zero. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Filter Predictable Reference
open JSP960.TerminalDegreeAdaptive JSP960.CodegreeMomentAssembly JSP960.BookPrivateCavity.SameM
open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.BookJointSurvival
open scoped Classical Topology
noncomputable section

def nativeFixedSupercriticalTVFailure (c ε : ℝ) (n : ℕ) (z : OriginalRank n) : Bool :=
  let q := nativeActualTerminalQ n z
  let k := nativeFixedSupercriticalSampleSize n z c
  let G := terminalSampleHost n z
  if h : 0<n ∧ k≤(univ : Finset (Fin n)).card ∧ 0<q ∧ q<1 then
    t4ClassicalBit (halfMassL1 (nativeHostHoleLabelledLaw G univ k h.2.1 ⟨0,h.1⟩)
      (nativeERResidualLabelledLaw k q h.2.2.1 h.2.2.2)<1-ε)
  else true

theorem native_actual_fixed_supercritical_tv_tends_one (c ε : ℝ) (hc : 4<c) (hε : 0<ε) :
    Tendsto (fun n=>prob (nativeRankSampleLaw n) (nativeFixedSupercriticalTVFailure c ε n))
      atTop (𝓝 0) := by
  have hNon (n : ℕ) : 0≤prob (nativeRankSampleLaw n) (nativeFixedSupercriticalTVFailure c ε n) := by
    unfold prob
    exact sum_nonneg fun z hz=>mul_nonneg ((nativeRankSampleLaw n).weight_nonneg z hz)
        (by unfold bit; split <;> norm_num)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    terminal_host_degree_bad_tendsto (Eventually.of_forall hNon) ?_
  filter_upwards [native_0795_actual_fixed_supercritical_support_separation c ε hc hε,
    eventually_ge_atTop (1:ℕ)] with n hTV hn
  refine prob_mono_on (nativeRankSampleLaw n) _ _ (fun z _ hz=>?_ )
  by_contra hh
  have hG : terminalHostDegreeBad n z=false := Bool.eq_false_of_not_eq_true hh
  let d : Fin n := ⟨0,hn⟩
  obtain ⟨hk,hq,h1,hT⟩ := hTV z hG d
  unfold nativeFixedSupercriticalTVFailure at hz
  dsimp only at hz
  rw [dite_eq_left ⟨hn,hk,hq,h1⟩] at hz
  exact (not_lt_of_ge hT) ((t4ClassicalBit_iff _).mp hz)

#print axioms native_actual_fixed_supercritical_tv_tends_one
end
end JSP960.CriticalQuery.FixedSample

