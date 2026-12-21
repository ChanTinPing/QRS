module

public import CriticalQueryActualLateNativeDegreeEnergyCarrier
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Filter Predictable JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open JSP960.BookPrivateCavity.SameM JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.CodegreeMomentAssembly JSP960.TerminalDegreeAdaptive JSP960.RemovalProcess JSP960.TerminalInvariants
open scoped Topology
noncomputable section

theorem native_tuned_energy_probability_le_carrier
    (V : Type*) [Fintype V] [DecidableEq V] (a ε : ℝ)
    (hε : ε≤nativeCriticalEnergyTolerance a/8) :
    prob (nativeRankSampleLaw (Fintype.card V+2)) (nativeTunedEnergyBad a (Fintype.card V+2))≤
      prob (t4RankN (Fintype.card V+2)) (degreeEnergyCarrierBad V ε) := by
  let n := Fintype.card V+2
  change prob (t4RankN n) (nativeTunedEnergyBad a n)≤prob (t4RankN n) (degreeEnergyCarrierBad V ε)
  refine prob_mono_on _ _ _ ?_
  intro z _ hz
  have h := native_tuned_energy_gate_is_carrier V a z
  change nativeTunedEnergyBad a n z=degreeEnergyCarrierBad V (nativeCriticalEnergyTolerance a/8) z at h
  rw [h,degreeEnergyCarrierBad,decide_eq_true_eq] at hz
  unfold degreeEnergyCarrierBad
  rw [decide_eq_true_eq]
  have hn : 1≤(n:ℝ) := by
    unfold n
    push_cast
    linarith only [Nat.cast_nonneg (α:=ℝ) (Fintype.card V)]
  have hh := Real.rpow_le_rpow_of_exponent_le hn hε
  exact (mul_le_mul_of_nonneg_left hh (pow_nonneg (Real.sqrt_nonneg _) _)).trans_lt hz

theorem native_tuned_energy_tendsto_of_carrier (a ε : ℝ)
    (hε : ε≤nativeCriticalEnergyTolerance a/8)
    (h : Tendsto (fun m : ℕ=>prob (t4RankN (Fintype.card (Fin m)+2))
      (degreeEnergyCarrierBad (Fin m) ε)) atTop (𝓝 0)) :
    Tendsto (fun n=>prob (nativeRankSampleLaw n) (nativeTunedEnergyBad a n)) atTop (𝓝 0) := by
  apply (tendsto_add_atTop_iff_nat 2).1
  change Tendsto (fun m : ℕ=>prob (nativeRankSampleLaw (m+2)) (nativeTunedEnergyBad a (m+2))) atTop (𝓝 0)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
  · exact Eventually.of_forall (fun m=>by
      unfold prob
      apply sum_nonneg
      intro z hz
      apply mul_nonneg ((nativeRankSampleLaw (m+2)).weight_nonneg z hz)
      cases nativeTunedEnergyBad a (m+2) z <;> simp [bit])
  · exact Eventually.of_forall (fun m=>by
      have hm := native_tuned_energy_probability_le_carrier (Fin m) a ε hε
      have he : prob (nativeRankSampleLaw (Fintype.card (Fin m)+2))
        (nativeTunedEnergyBad a (Fintype.card (Fin m)+2))=
        prob (nativeRankSampleLaw (m+2)) (nativeTunedEnergyBad a (m+2)) := by rw [Fintype.card_fin]
      rwa [he] at hm)

theorem native_tuned_annealed_adjacency_with_carrier_gate (a t ε : ℝ)
    (ha : (3/4:ℝ)≤a) (ha' : a<4/5) (hε : ε≤nativeCriticalEnergyTolerance a/8)
    (hU : Tendsto (fun m : ℕ=>prob (t4RankN (Fintype.card (Fin m)+2))
      (degreeEnergyCarrierBad (Fin m) ε)) atTop (𝓝 0))
    (hHole : Tendsto (nativeTunedMeanHoleDebt a t) atTop (𝓝 0)) :
    Tendsto (fun n=>halfMassL1 (nativeTunedActualMixture n t) (nativeTunedReferenceMixture n t))
      atTop (𝓝 0) :=
  native_tuned_annealed_adjacency_given_two_limits a t ha ha'
    (native_tuned_energy_tendsto_of_carrier a ε hε hU) hHole

#print axioms native_tuned_annealed_adjacency_with_carrier_gate
end
end JSP960.CriticalQuery.FixedSample
