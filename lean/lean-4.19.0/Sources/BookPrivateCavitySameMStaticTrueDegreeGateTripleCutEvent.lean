module

public import BookPrivateCavitySameMStaticTrueDegreeGateTripleCut
public import RemovalTerminalLawEarlyTrackingBFLMomentTimeline
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.IntegerCut
open Filter Real
open scoped Classical Topology
noncomputable section

theorem degree_gate_triple_large_mono (N r : ℕ) (G G' : Graph) (H : ∀ e∈G,e∈G') :
    degreeGateTripleLarge N r G → degreeGateTripleLarge N r G' := by
  rintro ⟨f,hf,he⟩
  exact ⟨f,hf,fun a b => H _ (he a b)⟩

theorem degree_gate_actual_triple_cut_event {a c : ℝ}
    (hc : 0<c) (hca : 6*c≤a) (hcw : 6*c≤2*sharedCutEta) (hcm : 6*c≤1/2) (q : ℝ) :
    ∃ r : ℕ, ∀ᶠ N : ℕ in atTop,
      let h := BookSingleSurvival.IntegerCut.actualCut (1/7) N
      let good := t4ActualGood N a
      trackingHit (physicalCompleteOffers N) ∅ (fun z=>¬good z.index z.graph)
        (fun z => z.index=h ∧ good z.index z.graph ∧ degreeGateTripleLarge N r z.graph)
        h (physicalCompleteTrackingState N) ≤ (N:ℝ)^(-q) := by
  obtain ⟨r,hr⟩ := exists_nat_gt (14*(q+3))
  refine ⟨r,?_⟩
  have he : 3-(r:ℝ)/14 < -q := by linarith
  have hC :=
    eventual_const_rpow_absorption (c:=3*2^(3*r:ℕ)) (a:=3-(r:ℝ)/14) (b:= -q) he
  filter_upwards [degree_gate_actual_triple_cut hc hca hcw hcm r,
    eventually_ge_atTop (12:ℕ),hC] with N hCut hN hC
  intro h good
  rw [guardedHostMean_eq_hit_exact_index _ good _ h h (physicalCompleteTrackingState N)
    (by simp [physicalCompleteTrackingState])]
  refine hCut.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity))
    (by positivity)).trans hC)
  have hn : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  have he := Real.rpow_le_one_of_one_le_of_nonpos hn (neg_nonpos.mpr hc.le)
  linarith

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
