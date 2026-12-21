module

public import SATReverseUniformSubstitution
@[expose] public section

/-! Extend the physical blind readout canonically to all (including
null) words before the child substitution. Thus even an untilted
counterfactual draw will read only a single genuine half and the
two bits. -/
noncomputable section
open scoped Classical ENNReal Topology ProbabilityTheory
open MeasureTheory ProbabilityTheory InformationTheory Response.SATModel.EnergyBridge Filter Set
namespace Response.SATModel.ReverseReport

variable {d : ℕ}

def canonical (K : HalfReader d) : HalfReader d := fun s a =>
  if s then forwardCla K a.1 (edgeLastClause d a.2) a.2.2.1
  else forwardVar K a.1 (edgeLastVariable d a.2) a.2.2.2

theorem canonical_live {K : HalfReader d} (hb : BitBlind K)
    (s : Bool) (a : SignedLiteralEdgeReport d) (ha : Live a) :
    K s a = canonical K s a := by
  cases s
  · exact hb.variable_live a ha
  · exact hb.clause_live a ha

theorem canonical_price {K : HalfReader d} (hb : BitBlind K) (s : Bool)
    (P : SignedLiteralEdgeReport d → ProbabilityMeasure (Output d)) :
    payAt P (canonical K s) = payAt P (K s) := by
  refine lintegral_congr_ae (ae_iff_of_countable.mpr fun a h=>?_ )
  exact congrArg (localTV (P a)) (canonical_live hb s a h).symm

theorem CountableFixed.paired_canonical {ε : ℝ≥0∞} (hε : 0<ε) :
    ∀ᶠ n : ℕ in atTop,∀ (Δ : SignedReports n) (h : CountableFixed n Δ) (E : FullReader Δ),
      ∃ K : HalfReader n, BitBlind K ∧ ∀ s,
        payAt (h.reply s) (canonical K s) ≤ ε ∧ payAt (canonical K s) (E.regenerate (canonical K) s) ≤ ε := by
  obtain ⟨D,δ,hδ,h1,h2⟩ := paired_tolerance hε
  filter_upwards [CountableFixed.small_blind hδ,small_signed_KL (untiltedBound_vanish false) hδ,
    small_signed_KL (untiltedBound_vanish true) hδ] with n hn hf ht Δ h E
  obtain ⟨K,hK,hc⟩ := hn Δ h
  let L := canonical K
  have hp (s : Bool) : payAt (h.reply s) (L s) ≤ massFactor * ENNReal.ofReal δ := by
    rw [show L=canonical K from rfl,canonical_price hK,payAt_real]
    exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (hc s)) _
  have hm (s : Bool) : payAt (E.substitute L s) (E.regenerate L s) ≤ massFactor * ENNReal.ofReal δ := by
    rw [payAt_real]
    apply mul_le_mul_right
    apply ENNReal.ofReal_le_ofReal
    cases s
    · exact hf _ _ (E.regenerate_charge L false)
    · exact ht _ _ (E.regenerate_charge L true)
  refine ⟨K,hK,fun s=>⟨(hp s).trans h1,?_⟩⟩
  exact (E.whole_regeneration L h s D).trans ((add_le_add
    (add_le_add (hp s) (add_le_add le_rfl (mul_le_mul_right (hp (!s)) _))) (hm s)).trans (h2 s))

#print axioms CountableFixed.paired_canonical
end Response.SATModel.ReverseReport
