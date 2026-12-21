module

public import ERChartWords
@[expose] public section

/-! The mass and hard-letter coordinates of the pushed report
measure are those of the scalar update, degree by degree. -/
noncomputable section
namespace Response.ERLower.Chart
open MeasureTheory Finset Filter Response.ER QRSColour
open scoped Classical Topology

variable {k n : ℕ} {d : ℝ} (hk : 2 ≤ k)

abbrev ratio (y : Fin n → T k) := compactOldRatio hk (col k) (u k) y

theorem ratio_eq (y : Fin n → T k) :
    ratio hk y = Channel.Z (oldWord (col k).letter y) / ER.Z k (inputs (scalars y)) := by
  rw [ratio,compactOldRatio,prior_z]

theorem ratio_nonneg (y : Fin n → T k) : 0 ≤ ratio hk y := by
  rw [ratio_eq]
  exact div_nonneg (channel_z_mem _).1 (z_pos hk _).le

theorem ratio_cont (n : ℕ) : Continuous (fun y : Fin n → T k => ratio hk y) :=
  (continuous_family_wordZ (col k) n).div
    (continuous_family_wordZ (symmetricFamily hk (u k)) n)
    fun y => (continuous_family_prior_positive hk (u k) y).ne'

theorem out_measurable (n : ℕ) : Measurable (out hk n) := by
  refine Measurable.prodMk ((continuous_message hk n).comp scalars_cont).measurable ?_
  apply Measurable.subtype_mk
  apply Measurable.of_eval
  intro a
  have raw : Continuous (fun y : Fin n → T k =>
      rawLetter (oldWord (col k).letter y) (some a)) :=
    continuous_channel_word (fun i (x : Fin n → T k) => (col k).letter (x i))
      (fun i b => ((col k).P b).continuous.comp (continuous_apply i))
      (fun _ => readLetter (some a)) (fun _ => continuous_const)
  exact raw.measurable.div (continuous_family_wordZ (col k) n).measurable

theorem paid_out (y : Fin n → T k) (a : Fin k) :
    ratio hk y * (out hk n y).2.val a =
      rawLetter (oldWord (col k).letter y) (some a) / ER.Z k (inputs (scalars y)) := by
  have h := weighted_colour_read (oldWord (col k).letter y)
    (oldWord (symmetricFamily hk (u k)).letter y) (some a)
  rw [prior_z] at h
  rw [ratio_eq]
  exact h

theorem scalar_raw (s : WordKernel.Inputs n) (a : Fin k) :
    eval (inputs s) (readLetter (some a)) =
      ER.Z k (inputs s) * ((1-(message hk s).val)/(k:ℝ)) := by
  have h := WordKernel.read_cavity hk s (some a)
  rw [WordKernel.product_eval] at h
  exact h

variable {P : ER.Law} {μ : ProbabilityMeasure (T k)}

theorem Balanced.scalar (h : Balanced P μ) (n : ℕ) (g : C(UnitInterval,ℝ)) :
    (∫ y, ratio hk y * g (out hk n y).1 ∂iid μ n) =
      ∫ s, g (message hk s) ∂listLaw P n := by
  let G (s : WordKernel.Inputs n) := g (message hk s) / ER.Z k (inputs s)
  have c : Continuous G := (g.continuous.comp (continuous_message hk n)).div (continuous_Z hk n)
    (fun s => (z_pos hk s).ne')
  refine Eq.trans ?_ ((h.word hk ER.live G c).trans ?_)
  · refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    rw [ratio_eq]
    change _ * g (message hk (scalars y)) = G _ * Channel.Z _
    unfold G
    ring
  exact integral_congr_ae (Eventually.of_forall fun s => div_mul_cancel₀ _ (z_pos hk s).ne')

theorem Balanced.colour (h : Balanced P μ) (n : ℕ) (g : C(UnitInterval,ℝ)) (a : Fin k) :
    (∫ y, ratio hk y * (g (out hk n y).1 * (out hk n y).2.val a) ∂iid μ n) =
      ∫ s, g (message hk s) * ((1-(message hk s).val)/(k:ℝ)) ∂listLaw P n := by
  let G (s : WordKernel.Inputs n) := g (message hk s) / ER.Z k (inputs s)
  have c : Continuous G := (g.continuous.comp (continuous_message hk n)).div (continuous_Z hk n)
    (fun s => (z_pos hk s).ne')
  refine Eq.trans ?_ ((h.word hk (readLetter (some a)) G c).trans ?_)
  · refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    rw [mul_left_comm,paid_out]
    change g (message hk (scalars y)) * _ = G _ * rawLetter _ (some a)
    unfold G
    ring
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  dsimp only
  rw [scalar_raw,← mul_assoc]
  unfold G
  rw [div_mul_cancel₀ _ (z_pos hk s).ne']

#print axioms Balanced.colour
end Response.ERLower.Chart
