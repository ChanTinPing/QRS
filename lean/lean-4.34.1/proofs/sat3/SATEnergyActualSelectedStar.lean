module

public import SATEnergyAssembledExactWindows
@[expose] public section

/-!
# The genuine full conditional mark law is one local selected product

The fixed compatible child histories are independent before the single
parent selection; the entire retained marked history (not just one
finite depth) has exactly the law of the physical half used by the
root clock. The full law is obtained using projective uniqueness on
the nested countable words.
-/
noncomputable section
open scoped Classical ENNReal BigOperators
open MeasureTheory ProbabilityTheory Filter Finset
namespace Response.SATModel.EnergyBridge

theorem actualArm_gather_count (p : WholeStar) (s : Bool) :
    (actualArm (gatherStar p) s).1 = (if s then p.1 else p.2).1 := by
  cases s <;> rfl

theorem actualChildren_preserve_ae {P : WholeHalf → Prop}
    (hP : MeasurableSet {p | P p}) (h : ∀ᵐ p ∂wholeBareLaw,P p) :
    ∀ᵐ p ∂wholeBareLaw,∀ c : PhysicalChildIndex p,P (indexedPhysicalHalf p c) := by
  have h' : ∀ᵐ p ∂wholeBareLaw,∀ a : HalfAddress,a.2.1 < (actualArm p a.1).1 →
      P (wholeChild a p) := by
    rw [ae_all_iff]
    intro a
    rw [← wholeStar_builds_bareLaw]
    have hg : MeasurableSet {p : WholeHalf | a.2.1 < (actualArm p a.1).1} :=
      ((Measurable.of_discrete (f := fun n : ℕ => a.2.1 < n)).comp
        (actualArm_count_measurable a.1)).setOf
    have hm : MeasurableSet {p : WholeHalf | a.2.1 < (actualArm p a.1).1 → P (wholeChild a p)} :=
      by
        convert hg.compl.union (hP.preimage (wholeChild_measurable a)) using 1
        ext q
        simp only [Set.mem_ofPred_eq,Set.mem_union,Set.mem_compl_iff,Set.mem_preimage]
        tauto
    apply (ae_map_iff gatherStar_measurable.aemeasurable hm).mpr
    filter_upwards [wholeStar_ae_each_child hP h] with p hp
    intro ha
    rw [actualArm_gather_count] at ha
    have hc := wholeChild_recovers p a ha
    have ht : ∀ i : Fin (if a.1 then p.1 else p.2).1,
        P (((if a.1 then p.1 else p.2).2 i).1) ∧ P (((if a.1 then p.1 else p.2).2 i).2) := by
      cases a.1 <;> simp [hp]
    rw [hc]
    cases a.2.2
    · simp [(ht ⟨a.2.1,ha⟩).1]
    · simp [(ht ⟨a.2.1,ha⟩).2]
  filter_upwards [h'] with p hp
  exact fun c => hp (physicalChildAddress p c) c.2.1.isLt

def assembledUnnormalized (p : WholeHalf) : Measure MarkedPath :=
  Measure.map (assembledHalf p) ((rawChildHistories p).restrict (keptChildHistories p))

theorem assembledUnnormalized_window (p : WholeHalf) (hp : goodBare p) (d : ℕ)
    (h : ∀ c,halfKernelVerified (indexedPhysicalHalf p c))
    (hc : ∀ c,∀ᵐ r ∂halfFullKernel (indexedPhysicalHalf p c),completeCodeCoherent r) :
    Measure.map (finiteWarningRead (d+1)) (assembledUnnormalized p) =
      ENNReal.ofReal (windowNormalizer p) • exactEncodedLaw (d+1) p := by
  rw [assembledUnnormalized,assembledHalf_window_map p d h (rawChildHistories_coherent p hc),
    assembledWindow_exact p hp d]

def pairWindowCoarse (d : ℕ) (x : WholeHalf × TrueAddressCode) : WholeHalf × TrueAddressCode :=
  (x.1,trimAddressCode d x.2)

theorem pairWindowCoarse_measurable (d : ℕ) : Measurable (pairWindowCoarse d) :=
  measurable_fst.prodMk ((Measurable.of_discrete (f := trimAddressCode d)).comp measurable_snd)

theorem assembledUnnormalized_coherent (p : WholeHalf)
    (hc : ∀ c,∀ᵐ r ∂halfFullKernel (indexedPhysicalHalf p c),completeCodeCoherent r) :
    ∀ᵐ r ∂assembledUnnormalized p,completeCodeCoherent r ∧ bareFromHistory r=p := by
  have hf : Measurable (fun r : MarkedPath => completeCodeCoherent r ∧ bareFromHistory r=p) :=
    completeCodeCoherent_measurable.and (bareFromHistory_measurable.eq measurable_const)
  apply (ae_map_iff (assembledHalf_measurable p).aemeasurable hf.setOf).mpr
  filter_upwards [ae_restrict_of_ae (rawChildHistories_coherent p hc) (s := keptChildHistories p)]
    with r hr
  exact ⟨assembledHalf_coherent p r hr,rfl⟩

theorem coherentFixedBare_from_windows (p : WholeHalf) (μ ν : Measure MarkedPath) [IsFiniteMeasure μ]
    (hμ : ∀ᵐ r ∂μ,completeCodeCoherent r ∧ bareFromHistory r=p)
    (hν : ∀ᵐ r ∂ν,completeCodeCoherent r ∧ bareFromHistory r=p)
    (hwin : ∀ d,Measure.map (finiteWarningRead (d+1)) μ = Measure.map (finiteWarningRead (d+1)) ν) :
    μ = ν := by
  have hbase : Measure.map (finiteWarningRead 0) μ = Measure.map (finiteWarningRead 0) ν := by
    have hproj (κ : Measure MarkedPath)
        (hκ : ∀ᵐ r ∂κ,completeCodeCoherent r ∧ bareFromHistory r=p) :
        Measure.map (finiteWarningRead 0) κ =
          Measure.map (trimAddressCode 0) (Measure.map (finiteWarningRead 1) κ) := by
      rw [Measure.map_map (Measurable.of_discrete (f := trimAddressCode 0)) (finiteWarningRead_measurable 1)]
      exact Measure.map_congr (hκ.mono (fun r hr => (hr.1 0).2))
    rw [hproj μ hμ,hproj ν hν,hwin 0]
  apply coherentLaws_unique pairWindowCoarse pairWindowCoarse_measurable μ ν
  · exact hμ.mono (fun r hr d => Prod.ext ((hr.1 d).1.trans (hr.1 (d+1)).1.symm) (hr.1 d).2)
  · exact hν.mono (fun r hr d => Prod.ext ((hr.1 d).1.trans (hr.1 (d+1)).1.symm) (hr.1 d).2)
  · intro d
    have he (κ : Measure MarkedPath)
        (hκ : ∀ᵐ r ∂κ,completeCodeCoherent r ∧ bareFromHistory r=p) :
        Measure.map (fun r : MarkedPath => r d) κ =
          Measure.map (fun S : TrueAddressCode => (p,S)) (Measure.map (finiteWarningRead d) κ) := by
      have hm : Measurable (fun S : TrueAddressCode => (p,S)) := measurable_const.prodMk measurable_id
      rw [Measure.map_map hm (finiteWarningRead_measurable d)]
      exact Measure.map_congr (hκ.mono (fun r hr => Prod.ext ((hr.1 d).1.trans hr.2) rfl))
    rw [he μ hμ,he ν hν]
    cases d with
    | zero => rw [hbase]
    | succ d => rw [hwin d]

theorem actualFullHalf_selectedChildren :
    ∀ᵐ p ∂wholeBareLaw,assembledUnnormalized p =
      ENNReal.ofReal (windowNormalizer p) • halfFullKernel p := by
  have hm : MeasurableSet {p | ∀ᵐ r ∂halfFullKernel p,completeCodeCoherent r} := by
    have he : {p | ∀ᵐ r ∂halfFullKernel p,completeCodeCoherent r} =
        {p | halfFullKernel p {r | ¬completeCodeCoherent r} = 0} := by ext p; exact ae_iff
    rw [he]
    exact measurableSet_eq_fun (halfFullKernel.measurable_coe completeCodeCoherent_measurable.not.setOf)
      measurable_const
  filter_upwards [halfKernelVerified_ae,halfFullKernel_coherent,halfFullKernel_owns_bare,
    actualChildren_preserve_ae halfKernelVerified_measurable halfKernelVerified_ae,
    actualChildren_preserve_ae hm halfFullKernel_coherent] with p hp hcoh hbare hchild hcc
  let _ : IsFiniteMeasure (assembledUnnormalized p) := by unfold assembledUnnormalized; infer_instance
  refine coherentFixedBare_from_windows p _ _ (assembledUnnormalized_coherent p hcc)
    (Measure.ae_smul_measure (hcoh.and hbare) _) (fun d => ?_)
  rw [assembledUnnormalized_window p hp.1 d hchild hcc,
    Measure.map_smul _ (finiteWarningRead_measurable _).aemeasurable,
    ← Kernel.map_apply _ (finiteWarningRead_measurable _),halfKernelVerified_is_exact hp (d+1)]

theorem actualFullHalf_compatibilityMass :
    ∀ᵐ p ∂wholeBareLaw,
      (rawChildHistories p) (keptChildHistories p) = ENNReal.ofReal (windowNormalizer p) := by
  filter_upwards [actualFullHalf_selectedChildren] with p hp
  have he := congrArg (fun m : Measure MarkedPath => m Set.univ) hp
  rw [assembledUnnormalized,Measure.map_apply (assembledHalf_measurable p) MeasurableSet.univ,
    Set.preimage_univ,Measure.restrict_apply_univ,_root_.smul_apply,measure_univ,smul_eq_mul,mul_one] at he
  exact he

#print axioms actualChildren_preserve_ae
#print axioms coherentFixedBare_from_windows
#print axioms actualFullHalf_selectedChildren
#print axioms actualFullHalf_compatibilityMass
end Response.SATModel.EnergyBridge
