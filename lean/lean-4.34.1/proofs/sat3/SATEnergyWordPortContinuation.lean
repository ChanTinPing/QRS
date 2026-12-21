module

public import SATEnergyBoundedWordInventory
public import SATEnergyUnbiasedOnwardBudget
public import Mathlib.Probability.ConditionalProbability
@[expose] public section

/-! A discrete word viewed from one named occurrence. Positive rows
are normalized restrictions of the genuine size-biased marked word
measure; zero rows get a one-letter word. Repeated symbols retain their
separate addresses and unrelated slots stay in original order. -/
noncomputable section
open scoped Classical ENNReal BigOperators
open MeasureTheory ProbabilityTheory Set
namespace Response.SATModel.EnergyBridge

variable {X : Type} [MeasurableSpace X] [Countable X] [MeasurableSingletonClass X]

structure AtWordPort (X : Type) where
  fst : CountedReport X
  snd : Fin fst.1

def wordPortEquiv (X : Type) : (Σ w : CountedReport X, Fin w.1) ≃ AtWordPort X where
  toFun p := ⟨p.1,p.2⟩
  invFun p := ⟨p.1,p.2⟩
  left_inv p := by cases p; rfl
  right_inv p := by cases p; rfl

instance : Countable (AtWordPort X) := Countable.of_equiv _ (wordPortEquiv X)
instance : MeasurableSpace (AtWordPort X) := ⊤
instance : DiscreteMeasurableSpace (AtWordPort X) :=
  inferInstanceAs (@DiscreteMeasurableSpace (AtWordPort X) ⊤)

def atPortLabel (w : AtWordPort X) : X := w.1.2 w.2

def atWordPortLaw (ν : Measure (CountedReport X)) : Measure (AtWordPort X) :=
  Measure.sum (fun p : AtWordPort X=>ν {p.1} • Measure.dirac p)

theorem atWordPort_integral (ν : Measure (CountedReport X)) {f : X→ℝ≥0∞}
    (hf : Measurable f) :
    (∫⁻ p,f (atPortLabel p) ∂atWordPortLaw ν) = ∫⁻ x,f x ∂wordSocketLaw ν := by
  have hF : Measurable (f ∘ atPortLabel) := hf.comp (measurable_of_countable _)
  unfold atWordPortLaw
  rw [lintegral_sum_measure,← (wordPortEquiv X).tsum_eq,(_root_.tsum_sigma' (α := ENNReal))]
  change (∑' w : CountedReport X,∑' i : Fin w.1,
    ∫⁻ p,(f ∘ atPortLabel) p ∂(ν {w} • Measure.dirac ⟨w,i⟩)) = _
  simp_rw [lintegral_smul_measure,lintegral_dirac' _ hF,smul_eq_mul,tsum_fintype,← Finset.mul_sum]
  change (∑' w : CountedReport X,ν {w} * wordErrors f w) = _
  change _ = ∫⁻ x,f x ∂fullWordSocketLaw ν
  rw [fullWordSocketLaw_read _ hf]
  let _ : MeasurableSingletonClass (CountedReport X) := countedReport_singleton
  conv_rhs => rw [← Measure.sum_smul_dirac ν,lintegral_sum_measure]
  simp_rw [lintegral_smul_measure,lintegral_dirac' _ (wordErrors_measurable hf),smul_eq_mul]

theorem atWordPort_map (ν : Measure (CountedReport X)) :
    Measure.map atPortLabel (atWordPortLaw ν) = wordSocketLaw ν := by
  ext U hU
  have hm : Measurable (atPortLabel : AtWordPort X→X) := measurable_of_countable _
  let f : X→ℝ≥0∞ := U.indicator 1
  have hf : Measurable f := measurable_const.indicator hU
  rw [← lintegral_indicator_one hU,lintegral_map hf hm,atWordPort_integral ν hf,lintegral_indicator_one hU]

omit [MeasurableSingletonClass X] in
theorem atWordPort_singleton (ν : Measure (CountedReport X)) (p : AtWordPort X) :
    atWordPortLaw ν {p}=ν {p.1} := by
  unfold atWordPortLaw
  rw [Measure.sum_apply _ (measurableSet_singleton _),tsum_eq_single p]
  · simp [_root_.smul_apply,Measure.dirac_apply']
  · intro q hq
    rw [_root_.smul_apply,Measure.dirac_apply' _ (measurableSet_singleton _),
      Set.indicator_of_notMem (by simpa using hq),smul_zero]

def defaultWordPort (a : X) : AtWordPort X := ⟨⟨1,fun _=>a⟩,0⟩

def markContinuation (ν : Measure (CountedReport X)) (a : X) : Measure (AtWordPort X) :=
  if (wordSocketLaw ν) {a}=0 then Measure.dirac (defaultWordPort a)
  else ProbabilityTheory.cond (atWordPortLaw ν) (atPortLabel ⁻¹' {a})

theorem atWordPort_fiber (ν : Measure (CountedReport X)) (a : X) :
    atWordPortLaw ν (atPortLabel ⁻¹' {a})=(wordSocketLaw ν) {a} := by
  rw [← atWordPort_map ν,Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]

theorem markContinuation_mass (ν : Measure (CountedReport X)) (a : X)
    (hn : (wordSocketLaw ν) {a}≠0) (p : AtWordPort X) :
    markContinuation ν a {p} =
      if atPortLabel p=a then ν {p.1}/(wordSocketLaw ν) {a} else 0 := by
  rw [markContinuation,ite_eq_right hn,cond_apply
    ((measurableSet_singleton a).preimage (measurable_of_countable _)),atWordPort_fiber]
  rw [Set.inter_comm]
  by_cases hp : atPortLabel p=a
  · have he : ({p} : Set (AtWordPort X))∩atPortLabel ⁻¹' {a}={p} :=
      Set.inter_eq_left.mpr (Set.singleton_subset_iff.mpr hp)
    rw [he,ite_eq_left hp,atWordPort_singleton,div_eq_mul_inv,mul_comm]
  · have he : ({p} : Set (AtWordPort X))∩atPortLabel ⁻¹' {a}=∅ := by
      ext q
      simp only [Set.mem_inter_iff,Set.mem_singleton_iff,Set.mem_preimage,Set.mem_empty_iff_false]
      exact ⟨fun h=>hp (h.1 ▸ h.2),False.elim⟩
    rw [he,measure_empty,mul_zero,ite_eq_right hp]

theorem markContinuation_probability (ν : Measure (CountedReport X)) [IsFiniteMeasure (wordSocketLaw ν)] (a : X) :
    IsProbabilityMeasure (markContinuation ν a) := by
  by_cases h : (wordSocketLaw ν) {a}=0
  · rw [markContinuation,ite_eq_left h]
    infer_instance
  · constructor
    rw [markContinuation,ite_eq_right h,cond_apply
      ((measurableSet_singleton a).preimage (measurable_of_countable _)),Set.inter_univ,atWordPort_fiber,
      ENNReal.inv_mul_cancel h (measure_ne_top _ _)]

def markContinuationKernel (ν : Measure (CountedReport X)) : Kernel X (AtWordPort X) :=
  ⟨markContinuation ν,measurable_of_countable _⟩

theorem markContinuation_isMarkov (ν : Measure (CountedReport X)) [IsFiniteMeasure (wordSocketLaw ν)] :
    IsMarkovKernel (markContinuationKernel ν) :=
  ⟨markContinuation_probability ν⟩

def onwardsWord : AtWordPort X→CountedReport X
  | ⟨⟨0,_⟩,i⟩ => Fin.elim0 i
  | ⟨⟨n+1,w⟩,i⟩ => ⟨n,Fin.removeNth i w⟩

#print axioms atWordPort_map
#print axioms markContinuation_mass
#print axioms markContinuation_isMarkov
end Response.SATModel.EnergyBridge
