module

public import ERChartMix
public import ERWarningRead
@[expose] public section

/-! The outgoing point records the exact symmetric scalar and the
physical posterior. At zero total weight all hard masses are zero. -/
noncomputable section
namespace Response.ERLower.Chart
open MeasureTheory Finset Filter Response.ER QRSColour
open scoped Classical Topology

variable {k n : ℕ} {d : ℝ} (hk : 2 ≤ k)

def scalars (y : Fin n → T k) := fun i => (y i).1

theorem scalars_cont : Continuous (@scalars k n) :=
  continuous_pi fun i => continuous_fst.comp (continuous_apply i)

def out (n : ℕ) (y : Fin n → T k) : T k :=
  (message hk (scalars y),⟨fun a => normalizedLetter (oldWord (col k).letter y) (some a),
    fun _ => normalized_letter_nn _ _,by
      have h := normalized_sum_le (oldWord (col k).letter y)
      rw [Fintype.sum_option] at h
      exact (le_add_of_nonneg_left (normalized_letter_nn _ _)).trans h⟩)

theorem symmetric_eq (x : T k) :
    (symmetricFamily hk (u k)).letter x = WordKernel.prior hk x.1 := by
  have ext (p q : Channel.Letter k) (e : p.p = q.p) : p = q := by
    cases p
    cases q
    congr
  exact ext _ _ (funext fun _ => scaled x)

theorem symmetric_word (y : Fin n → T k) :
    oldWord (symmetricFamily hk (u k)).letter y =
      List.ofFn (WordKernel.prior hk ∘ scalars y) := by
  unfold oldWord
  exact congrArg List.ofFn (funext fun i => symmetric_eq hk (y i))

theorem prior_z (y : Fin n → T k) :
    Channel.Z (oldWord (symmetricFamily hk (u k)).letter y) =
      ER.Z k (inputs (scalars y)) := by
  rw [symmetric_word]
  exact WordKernel.eval_prior hk _ _

theorem prior_out (y : Fin n → T k) (a : Fin k) :
    normalizedLetter (oldWord (symmetricFamily hk (u k)).letter y) (some a) =
      (1-(message hk (scalars y)).val)/(k:ℝ) := by
  rw [normalizedLetter,prior_z,symmetric_word,rawLetter,WordKernel.eval_prior]
  have h := WordKernel.read_cavity hk (scalars y) (some a)
  rw [WordKernel.product_eval] at h
  rw [h,mul_div_cancel_left₀ _ (z_pos hk _).ne']
  rfl

theorem scaled_out (n : ℕ) (y : Fin n → T k) :
    scaledPrior (1/k) (u k) (out hk n y) = compactOldPrior hk (u k) y := by
  rw [scaled,compactOldPrior,prior_out]
  rfl

def Push (d : ℝ) (μ ν : ProbabilityMeasure (T k)) :=
  ∀ f : C(T k,ℝ), (∑' n, poissonMass d n *
    (∫ y, compactOldRatio hk (col k) (u k) y * f (out hk n y)
      ∂Measure.pi (fun _ : Fin n => μ.toMeasure))) = ∫ x, f x ∂ν.toMeasure

theorem stationary (hd : 0 < d) {P : ER.Law} {μ ν : ProbabilityMeasure (T k)}
    (hμ : Balanced P μ) (hν : Balanced P ν)
    (maximal : ∀ τ, Balanced P τ → value hk d τ ≤ value hk d μ)
    (push : Push hk d μ ν) : ν = μ :=
  actual_compact_ER_stationary hk (col k) (u k) μ ν hd (hμ.difference hν) (out hk)
    (scaled_out hk) (fun _ _ _ => rfl) push (separates hk) (potential_max hk hμ hν maximal)

#print axioms stationary
end Response.ERLower.Chart
