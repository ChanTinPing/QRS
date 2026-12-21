module

public import SATReverseSocketTail
@[expose] public section

/-! Sum the local errors for a single genuine draw, retaining the
original named occurrence before passing to the degree cutoff. -/
noncomputable section
open scoped Classical ENNReal Topology ProbabilityTheory
open MeasureTheory ProbabilityTheory InformationTheory Response.SATModel.EnergyBridge Filter Set
namespace Response.SATModel.ReverseReport

variable {d : ℕ} {Γ : SignedReports d}

theorem summedChildren (s : Bool) (f : SignedLiteralEdgeReport d → ℝ≥0∞) (D : ℕ) :
    (∫⁻ a, ∫⁻ p,childPay f p ∂actualDraw s a ∂realSignedSocketIntensity d) ≤
      rootTail s D + D * (∫⁻ a,f a ∂realSignedSocketIntensity d) := by
  let ν := (nativeLiteralWordSides d).law s
  have hw : wordSocketLaw ν = realSignedSocketIntensity d := (nativeLiteralWordSides d).same s
  rw [true_mark_integral,rootTail_eq d,← hw,← atWordPort_integral ν (measurable_of_countable _)]
  unfold wordAtDepth
  rw [atWordPort_integral_word,atWordPort_integral_word,atWordPort_integral_word]
  let _ : MeasurableSingletonClass (CountedReport (SignedLiteralEdgeReport d)) := countedReport_singleton
  rw [← lintegral_const_mul _ (measurable_of_countable _),
    ← lintegral_add_left (measurable_of_countable _)]
  apply lintegral_mono
  intro w
  let b := ∑ i : Fin w.1,f (w.2 i)
  change (∑ _ : Fin w.1,min 1 b) ≤
    (∑ _ : Fin w.1,if D<w.1 then (1:ℝ≥0∞) else 0)+ D*b
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  by_cases hb : D<w.1
  · rw [ite_eq_left hb]
    exact (mul_le_mul_right (min_le_left _ _) _).trans (le_add_of_nonneg_right bot_le)
  · rw [ite_eq_right hb,mul_zero,zero_add]
    exact mul_le_mul' (Nat.cast_le.mpr (le_of_not_gt hb)) (min_le_right _ _)

def FullReader.substitute (E : FullReader Γ) (K : HalfReader d) (s : Bool)
    (a : SignedLiteralEdgeReport d) : ProbabilityMeasure (Output d) :=
  ⟨fromCountable (E.childRead K s) ∘ₘ actualDraw s a,inferInstance⟩

def FullReader.regenerate (E : FullReader Γ) (K : HalfReader d) (s : Bool)
    (a : SignedLiteralEdgeReport d) : ProbabilityMeasure (Output d) :=
  ⟨fromCountable (E.childRead K s) ∘ₘ effectiveDraw s a,inferInstance⟩

def payAt (P Q : SignedLiteralEdgeReport d → ProbabilityMeasure (Output d)) :=
  ∫⁻ a,localTV (P a) (Q a) ∂realSignedSocketIntensity d

theorem FullReader.substitution_paid (E : FullReader Γ) (K : HalfReader d)
    (h : CountableFixed d Γ) (s : Bool) (D : ℕ) :
    payAt (h.reply s) (E.substitute K s) ≤
      rootTail s D + D * payAt (h.reply (!s)) (K (!s)) := by
  refine le_trans ?_ (summedChildren s (fun a=>localTV (h.reply (!s) a) (K (!s) a)) D)
  apply lintegral_mono_ae
  have hlo : ∀ᵐ a ∂realSignedSocketIntensity d,Live a :=
    ae_iff_of_countable.mpr fun _ ha=>ha
  filter_upwards [hlo] with a ha
  unfold localTV
  rw [E.fixed_reply h s ha]
  exact (tv_mix (actualDraw s a) (E.trueRead h s) (E.childRead K s)).trans
    (lintegral_mono (E.childRead_bound K h s))

theorem FullReader.regenerate_charge (E : FullReader Γ) (K : HalfReader d) (s : Bool) :
    (∑' a,(nativeLiteralWordSides d).portMass a * klDiv
      (E.substitute K s a : Measure (Output d)) (E.regenerate K s a : Measure (Output d))) ≤
      untiltedBound d s :=
  le_trans ((_root_.tsum_le_tsum (α := ENNReal)) (fun a=>mul_le_mul_right
    (klDiv_comp_right_le (actualDraw s a) (effectiveDraw s a) (fromCountable (E.childRead K s))) _))
    (effective_pay_sum d s)

#print axioms FullReader.substitution_paid
#print axioms FullReader.regenerate_charge
end Response.SATModel.ReverseReport
