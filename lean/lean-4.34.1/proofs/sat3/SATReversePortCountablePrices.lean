module

public import SATEnergyCountableBayes
public import SATReversePhysicalBayes
@[expose] public section

/-! The sums are over *marked* words: the position is summed outside
the hidden word and a whole public type is held fixed for Bayes. -/
noncomputable section
open scoped Classical ENNReal
open MeasureTheory Response.SATModel.EnergyBridge Set Filter
namespace Response.SATModel.ReverseReport.BayesProof

variable {d n : ℕ} {Γ : SignedReports d}
abbrev RPort (d : ℕ) := AtWordPort (SignedLiteralEdgeReport d)

theorem grouped (d : ℕ) (s : Bool)
    (g : ∀ n : ℕ, (Fin n→Bool) → Fin n → (Fin n→SignedLiteralEdgeReport d) → ℝ≥0∞) :
    (∑' p : RPort d, (nativeLiteralWordSides d).law s {p.1} *
      g p.1.1 (publicSigns s p.1) p.2 p.1.2) =
      ∑' n : ℕ,∑' i : Fin n,∑' signs : Fin n→Bool,∑' w : Fin n→SignedLiteralEdgeReport d,
        wordRate d s ⟨n,signs⟩ w * g n signs i w := by
  rw [← (wordPortEquiv (SignedLiteralEdgeReport d)).tsum_eq,(_root_.tsum_sigma' (α := ENNReal))]
  change (∑' w : CountedReport (SignedLiteralEdgeReport d),∑' i : Fin w.1,
    (nativeLiteralWordSides d).law s {w} * g w.1 (publicSigns s w) i w.2) = _
  rw [(_root_.tsum_sigma' (α := ENNReal))]
  apply tsum_congr
  intro n
  change (∑' w : Fin n→SignedLiteralEdgeReport d,∑' i : Fin n,
    (nativeLiteralWordSides d).law s {⟨n,w⟩} * g n (publicSigns s ⟨n,w⟩) i w) = _
  rw [(_root_.tsum_comm (α := ENNReal))]
  apply tsum_congr
  intro i
  symm
  rw [(_root_.tsum_comm (α := ENNReal))]
  apply tsum_congr
  intro w
  rw [tsum_eq_single (publicSigns s ⟨n,w⟩)]
  · simp [wordRate]
  · intro t ht
    simp [wordRate,Ne.symm ht]

def seatRead (Γ : SignedReports d) (s : Bool) (f : PortReader d) (p : RPort d) :=
  (tiltedInputs Γ s p).map (f p.1.1 (publicSigns s p.1) p.2)

theorem mark_read (Γ : SignedReports d) (s : Bool) (f : PortReader d)
    (hm : ∀ n signs i, Measurable (f n signs i)) (h : PortBayes Γ s f)
    (j : SignedLiteralEdgeReport d)
    {E : Set (CompactPosterior (SignedLiteralEdgeReport d))} (hE : MeasurableSet E) :
    (∑' p : RPort d, (nativeLiteralWordSides d).law s {p.1} *
      ∫⁻ q in E,(compactPosteriorCoeff j q : ℝ≥0∞) ∂seatRead Γ s f p) =
      ∑' p : RPort d, (nativeLiteralWordSides d).law s {p.1} *
        (if atPortLabel p=j then seatRead Γ s f p E else 0) := by
  let g := fun (n : ℕ) (signs : Fin n→Bool) (i : Fin n) (w : Fin n→SignedLiteralEdgeReport d) =>
    ∫⁻ u in f n signs i ⁻¹' E,(compactPosteriorCoeff j (f n signs i u) : ℝ≥0∞)
      ∂tiltedInputs Γ s ⟨⟨n,w⟩,i⟩
  let k := fun (n : ℕ) (signs : Fin n→Bool) (i : Fin n) (w : Fin n→SignedLiteralEdgeReport d) =>
    if w i=j then tiltedInputs Γ s ⟨⟨n,w⟩,i⟩ (f n signs i ⁻¹' E) else 0
  have H : (∑' p : RPort d,(nativeLiteralWordSides d).law s {p.1} *
      g p.1.1 (publicSigns s p.1) p.2 p.1.2) =
      ∑' p : RPort d,(nativeLiteralWordSides d).law s {p.1} *
        k p.1.1 (publicSigns s p.1) p.2 p.1.2 := by
    rw [grouped d s g,grouped d s k]
    apply tsum_congr
    intro n
    apply tsum_congr
    intro i
    apply tsum_congr
    intro signs
    have hT : MeasurableSet (f n signs i ⁻¹' E) := hE.preimage (hm n signs i)
    exact @h n signs i j (f n signs i ⁻¹' E) hT
  refine Eq.trans ?_ (H.trans ?_)
  · apply tsum_congr
    intro p
    unfold seatRead
    have hmj : Measurable (fun q=>(compactPosteriorCoeff j q : ℝ≥0∞)) :=
      ENNReal.continuous_coe.measurable.comp (compactPosteriorCoeff j).continuous.measurable
    rw [setLIntegral_map hE hmj (hm _ _ _)]
  · apply tsum_congr
    intro p
    unfold seatRead
    rw [Measure.map_apply (hm _ _ _) hE]
    rfl

#print axioms mark_read
end Response.SATModel.ReverseReport.BayesProof
