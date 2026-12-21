module

public import SATEnergyBoundedWordInventory
public import SATEnergyTypedInventoryRounding
@[expose] public section

/-! Assemble projected, cut bounded-degree word measures into the actual
finite real inventory. The exact shared socket equations can now be
rationalized/integerized without an additional balancing hypothesis. -/
noncomputable section
open scoped Classical ENNReal BigOperators
open MeasureTheory Set Finset
namespace Response.SATModel.EnergyBridge

variable {X : Type} [MeasurableSpace X] [Fintype X] [MeasurableSingletonClass X]

instance boundedWordLaw_finite (μ : Measure (CountedReport X)) [IsFiniteMeasure μ] (D : ℕ) :
    IsFiniteMeasure (boundedWordLaw μ D) := by
  constructor
  have hC : boundedWordLaw μ D Set.univ =
      μ ((Subtype.val : BoundedWord X D → CountedReport X) '' Set.univ) :=
    comap_subtypeVal_apply (boundedWordSet_measurable D) μ Set.univ
  exact hC ▸ measure_lt_top μ _

def boundedWordFrequency (μ : Measure (CountedReport X)) (D : ℕ) (w : BoundedWord X D) : ℝ :=
  (boundedWordLaw μ D).real {w}

def boundedWordPorts (D : ℕ) (w : BoundedWord X D) (a : X) : ℕ :=
  finitePortCount w.val a

theorem finiteWord_socket_equation_real (μ : Measure (CountedReport X)) [IsFiniteMeasure μ] (D : ℕ)
    (h : ∀ᵐ w ∂μ,w.1≤D) (a : X) :
    (wordSocketLaw μ).real {a}=∑ w : BoundedWord X D,
      boundedWordFrequency μ D w*(boundedWordPorts D w a:ℝ) := by
  unfold boundedWordFrequency boundedWordPorts Measure.real
  rw [finiteWord_socket_equation μ D h a,ENNReal.toReal_sum (fun w _ =>
    ENNReal.mul_ne_top (measure_ne_top (boundedWordLaw μ D) _) (ENNReal.natCast_ne_top (finitePortCount w.val a)))]
  simp only [ENNReal.toReal_mul,ENNReal.toReal_natCast]

theorem real_word_inventory_balanced
    (V C : Measure (CountedReport X)) [IsFiniteMeasure V] [IsFiniteMeasure C]
    {Dv Dc : ℕ} (hV : ∀ᵐ w ∂V,w.1≤Dv) (hC : ∀ᵐ w ∂C,w.1≤Dc)
    (h : wordSocketLaw V=wordSocketLaw C) :
    ∀ a, realLeftSlots (boundedWordFrequency V Dv) (boundedWordPorts Dv) a =
      realRightSlots (boundedWordFrequency C Dc) (boundedWordPorts Dc) a := by
  intro a
  unfold realLeftSlots realRightSlots
  rw [← finiteWord_socket_equation_real V Dv hV,← finiteWord_socket_equation_real C Dc hC,h]

theorem bounded_word_rounding
    (V C : Measure (CountedReport X)) [IsFiniteMeasure V] [IsFiniteMeasure C]
    {Dv Dc : ℕ} (hV : ∀ᵐ w ∂V,w.1≤Dv) (hC : ∀ᵐ w ∂C,w.1≤Dc)
    (h : wordSocketLaw V=wordSocketLaw C) (N : ℕ) :
    ∀ a, roundedLeftSlots N (boundedWordFrequency V Dv) (boundedWordPorts Dv) a +
      typedSingletonDeficit N (boundedWordFrequency V Dv) (boundedWordFrequency C Dc)
        (boundedWordPorts Dv) (boundedWordPorts Dc) a =
      roundedRightSlots N (boundedWordFrequency C Dc) (boundedWordPorts Dc) a := by
  intro a
  exact (typed_rounding_exact_sockets N _ _ _ _ (fun _ => by unfold boundedWordFrequency; positivity)
    (fun _ => by unfold boundedWordFrequency; positivity) (real_word_inventory_balanced V C hV hC h) a).1

#print axioms finiteWord_socket_equation_real
#print axioms real_word_inventory_balanced
#print axioms bounded_word_rounding
end Response.SATModel.EnergyBridge
