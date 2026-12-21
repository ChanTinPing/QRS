module

public import Response.SATModel.Certified
@[expose] public section
/-!
# A single common prior for sign, planting and model transfer

The small scalar box has exactly one zero; the choice here names it and does
not impose another prior-selection assumption downstream.
-/
noncomputable section
namespace Response.SATModel.Boundary
open MeasureTheory Real Filter Upper _root_.Response.SATModel.Field
open ER (Law)
open scoped Topology

def density : ℝ := verified_zero.choose
theorem density_range : density ∈ Set.Ioo lower upper := verified_zero.choose_spec.1

def prior : Law := verified_zero.choose_spec.2.choose

theorem in_box : prior ∈ Box := verified_zero.choose_spec.2.choose_spec.1
theorem chosen : ZeroAt density prior := verified_zero.choose_spec.2.choose_spec.2
theorem density_pos : 0 < density := lt_trans (by norm_num [lower]) density_range.1
theorem density_lt : density < 8 := density_range.2.trans (by norm_num [upper])

def rate := 3*density/2
theorem rate_pos : 0 < rate := div_pos (mul_pos (by norm_num) density_pos) (by norm_num)
theorem rates {a : ℝ} (ha : a ∈ Set.Ioo lower upper) :
    3*a/2 ∈ Rates := by
  constructor
  · unfold lo;linarith only [ha.1]
  · unfold hi;linarith only [ha.2]
theorem rate_mem : rate ∈ Rates := rates density_range

theorem stationary : SAT.scalar rate prior = prior := chosen.stationary
theorem regular : SAT.Regular prior := chosen.regular
theorem second_pos : 0 < ∫ x,x.val*x.val ∂prior.toMeasure := by
  have h := (endpoints in_box (r:=(2,2672612650,2672628638)) (by decide +kernel)).1
  change (2672612650:ℤ) ≤ (10000000000:ℝ) * moment prior 2 at h
  rw [moment] at h
  simp only [sq,Int.cast_ofNat] at h
  linarith only [h]

theorem unique {b : ℝ} {P : Law} (hb : b ∈ Set.Ioo lower upper)
    (hp : P ∈ Box) (hz : ZeroAt b P) : b = density ∧ P = prior := by
  have he : Field.score (3*b/2) P = Field.score (3*density/2) prior := by
    rw [score_trial hz.regular hz.nonneg,score_trial regular chosen.nonneg,hz.score,chosen.score]
  obtain ⟨hu,hv⟩ := verified_unique (rates hb) (rates density_range)
    hp in_box hz.stationary stationary he
  exact ⟨by linarith,hv⟩

theorem upper_tail {a : ℝ} {m : ℕ → ℕ} (ha : density < a)
    (hm : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 a)) :
    ∃ r k : ℝ, 0 < r ∧ 0 < k ∧ ∀ᶠ n in atTop,
      scarce n (m n) r ≤ exp (-k*n) ∧
      ∀ u, properScarce u n (m n) r ≤ exp (-k*n + 8*(a+1)) :=
  chosen.strict_upper ha hm

theorem unsat {a : ℝ} {m : ℕ → ℕ} (ha : density < a)
    (hm : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 a)) :
    Tendsto (fun n => fixedSat n (m n)) atTop (𝓝 0) ∧
      ∀ u, Tendsto (fun n => properSat u n (m n)) atTop (𝓝 0) :=
  chosen.unsat ha hm

#print axioms second_pos
#print axioms unique
#print axioms upper_tail
#print axioms unsat
end Response.SATModel.Boundary
