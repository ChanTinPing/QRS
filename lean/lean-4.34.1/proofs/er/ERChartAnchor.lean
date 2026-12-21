module

public import ERChartPaid
public import Response.ERLower.QRSColourAnchor
@[expose] public section

/-! Star values of the two pure disclosure regimes. -/
noncomputable section
namespace Response.ERLower.Chart
open MeasureTheory Finset Filter Response.ER QRSColour Response.ER.Probe
open scoped Classical Topology

variable {k n : ℕ} {d : ℝ} (hk : 2 ≤ k)

variable {P : ER.Law} {μ : ProbabilityMeasure (T k)}

theorem all_inputs {p : T k → Prop} (h : ∀ᵐ t ∂μ.toMeasure, p t) (n : ℕ) :
    ∀ᵐ y ∂iid μ n, ∀ i, p (y i) := by
  rw [ae_all_iff]
  exact fun i => (Measure.tendsto_eval_ae_ae (μ:=fun _ : Fin n => μ.toMeasure)
    (i:=i)).eventually h

theorem flat_star (n : ℕ)
    (a : ∀ᵐ t ∂μ.toMeasure, ∀ i, t.2.val i = (1-t.1.val)/(k:ℝ)) :
    star hk n μ = 0 := by
  have ext (p q : Channel.Letter k) (e : p.p = q.p) : p = q := by
    cases p
    cases q
    congr
  unfold star
  apply integral_eq_zero_of_ae
  filter_upwards [all_inputs a n] with y hy
  have eq : oldWord (col k).letter y = oldWord (symmetricFamily hk (u k)).letter y := by
    rw [symmetric_word]
    exact congrArg List.ofFn (funext fun i => ext _ _ (funext (hy i)))
  change entropyMass (ratio hk y) = 0
  rw [ratio,compactOldRatio,eq,div_self (show Channel.Z (oldWord
    (symmetricFamily hk (u k)).letter y) ≠ 0 from (continuous_family_prior_positive hk (u k) y).ne')]
  simp [entropyMass]

theorem pure_z (y : Fin n → T k) (hy : ∀ i, ∃ b, (col k).letter (y i) = revealedLetter b) :
    Channel.Z (oldWord (col k).letter y) = 0 ∨ Channel.Z (oldWord (col k).letter y) = 1 := by
  choose b hb using hy
  have eq : oldWord (col k).letter y = (List.ofFn b).map revealedLetter := by
    rw [List.map_ofFn]
    exact congrArg List.ofFn (funext hb)
  rw [eq,Channel.Z,revealed_word_eval]
  unfold ER.live
  split <;> simp

theorem pure_star (n : ℕ) (h : Balanced P μ)
    (a : ∀ᵐ t ∂μ.toMeasure, ∃ b, (col k).letter t = revealedLetter b) :
    star hk n μ = -(∫ s, Real.log (ER.Z k (inputs s)) ∂listLaw P n) := by
  let g (s : WordKernel.Inputs n) := -Real.log (ER.Z k (inputs s)) / ER.Z k (inputs s)
  have c : Continuous g := ((continuous_Z hk n).log (fun s => (z_pos hk s).ne')).neg.div
    (continuous_Z hk n) (fun s => (z_pos hk s).ne')
  refine Eq.trans ?_ ((h.word hk ER.live g c).trans ?_)
  · apply integral_congr_ae
    filter_upwards [all_inputs a n] with y hy
    change entropyMass (ratio hk y) = g (scalars y) * Channel.Z _
    rw [ratio_eq,entropy_indicator _ (z_pos hk _) (pure_z y hy),mul_comm]
  rw [← integral_neg]
  exact integral_congr_ae (Eventually.of_forall fun s => div_mul_cancel₀ _ (z_pos hk s).ne')

#print axioms pure_star
#print axioms flat_star
end Response.ERLower.Chart
