module

public import ERChartTensor
public import ERWarningMix
@[expose] public section

/-! The physical incoming word has the calibrated scalar-dependent
law even under tests of the complete list of scalars. -/
noncomputable section
namespace Response.ERLower.Chart
open MeasureTheory Finset Filter Response.ER QRSColour
open scoped Classical Topology

variable {k n : ℕ} {d : ℝ} (hk : 2 ≤ k)

def observe (a : Option (Fin k)) (x : T k) := (letterLaw ((col k).letter x)).w a

theorem observe_cont (a : Option (Fin k)) : Continuous (observe a) := by
  cases a with
  | none =>
    have hs : Continuous (fun x : T k => ∑ b, (col k).P b x) :=
      continuous_finsetSum (Finset.univ : Finset (Fin k)) fun b _ => ((col k).P b).continuous
    exact continuous_const.sub hs
  | some b => exact ((col k).P b).continuous

theorem blank_read {X : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] (μ : ProbabilityMeasure X) (p : X → ER.Probe.Law (Option (Fin k)))
    (cp : ∀ a, Continuous (fun x => (p x).w a)) (f : X → ℝ) (cf : Continuous f) :
    (∫ x, f x * (p x).w none ∂μ.toMeasure) +
      (∑ a, ∫ x, f x * (p x).w (some a) ∂μ.toMeasure) = ∫ x, f x ∂μ.toMeasure := by
  have e := integral_finsetSum (μ:=μ.toMeasure) univ
    (f:=fun a x => f x * (p x).w a) (fun a _ =>
      (cf.mul (cp a)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  rw [Fintype.sum_option (f:=fun a => ∫ x, f x * (p x).w a ∂μ.toMeasure)] at e
  rw [← e]
  simp only [← mul_sum,ER.Probe.Law.total,mul_one]

variable {P : ER.Law} {μ : ProbabilityMeasure (T k)}

theorem Balanced.letter (h : Balanced P μ) (a : Option (Fin k)) (g : C(UnitInterval,ℝ)) :
    (∫ t, g t.1 * observe a t ∂μ.toMeasure) =
      ∫ s, g s * (WordKernel.theta hk s).w a ∂P.toMeasure := by
  cases a with
  | some b => exact h.2 g b
  | none =>
    have e := blank_read μ (fun t => letterLaw ((col k).letter t)) observe_cont
      (fun t => g t.1) (g.continuous.comp continuous_fst)
    have r := blank_read P (WordKernel.theta hk) (WordKernel.theta_cont hk) g g.continuous
    rw [h.1 g] at e
    have eq : (∑ b, ∫ t, g t.1 * (letterLaw ((col k).letter t)).w (some b) ∂μ.toMeasure) =
        ∑ b, ∫ s, g s * (WordKernel.theta hk s).w (some b) ∂P.toMeasure :=
      sum_congr rfl fun b _ => h.2 g b
    rw [eq] at e
    exact add_right_cancel (e.trans r.symm)

include hk in
theorem Balanced.word (h : Balanced P μ) (f : State k → ℝ)
    (g : (Fin n → UnitInterval) → ℝ) (cg : Continuous g) :
    (∫ y, g (scalars y) * Channel.E (oldWord (col k).letter y) f ∂iid μ n) =
      ∫ s, g s * eval (inputs s) f ∂listLaw P n := by
  let A (w : WordKernel.Word k n) (y : Fin n → T k) :=
    g (scalars y) * ∏ i, observe (w i) (y i)
  let B (w : WordKernel.Word k n) (s : WordKernel.Inputs n) :=
    g s * ∏ i, (WordKernel.theta hk (s i)).w (w i)
  have ca (w) : Continuous (A w) := (cg.comp scalars_cont).mul
    (continuous_finsetProd _ fun i _ => (observe_cont (w i)).comp (continuous_apply i))
  have cb (w) : Continuous (B w) := cg.mul
    (continuous_finsetProd _ fun i _ => (WordKernel.theta_cont hk (w i)).comp (continuous_apply i))
  have eq (w) : (∫ y, A w y ∂iid μ n) = ∫ s, B w s ∂listLaw P n :=
    tensor_transfer μ P Prod.fst continuous_fst g cg (fun i => observe (w i))
      (fun i s => (WordKernel.theta hk s).w (w i)) (fun i => observe_cont _)
      (fun i => WordKernel.theta_cont hk _) (fun i => h.letter hk _)
  have left (y : Fin n → T k) : g (scalars y) * Channel.E (oldWord (col k).letter y) f =
      ∑ w, A w y * f (physicalMissing w) := by
    rw [oldWord,actual_word_eval,ER.Probe.avg,mul_sum]
    exact sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm
  have right (s : WordKernel.Inputs n) : g s * eval (inputs s) f =
      ∑ w, B w s * f (physicalMissing w) := by
    rw [← WordKernel.product_eval hk s,ER.Probe.avg,mul_sum]
    exact sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm
  have : IsProbabilityMeasure (listLaw P n) := by unfold listLaw; infer_instance
  simp only [left,right]
  rw [integral_finsetSum _ (fun w _ =>
    ((ca w).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).mul_const _),
    integral_finsetSum _ (fun w _ =>
    ((cb w).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).mul_const _)]
  simp only [integral_mul_const,eq]

#print axioms Balanced.word
end Response.ERLower.Chart
