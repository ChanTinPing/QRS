module

public import SATEnergyFixedWindowBudget
public import SATEnergyWholeWarnings
@[expose] public section

/-! Direct bridge from the finite factory's real-valued Probe averages
to the probability-valued queue; empty fibres may be padded, but a
positive limiting address can never rely on padding. -/
noncomputable section
open scoped Classical ENNReal Topology
open MeasureTheory Filter Response.ER Finset

namespace Response.SATModel.EnergyBridge.WindowTrace
variable {I X : Type} [Fintype I]

def draw (μ : Probe.Law I) (f : I → AtWordPort X) : Measure (AtWordPort X) :=
  ∑ i, ENNReal.ofReal (μ.w i) • Measure.dirac (f i)

instance draw_prob (μ : Probe.Law I) (f : I → AtWordPort X) : IsProbabilityMeasure (draw μ f) := by
  constructor
  rw [draw,_root_.sum_apply]
  simp only [_root_.smul_apply,measure_univ,smul_eq_mul,mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => μ.nonneg i),μ.total,ENNReal.ofReal_one]

theorem draw_point (μ : Probe.Law I) (f : I → AtWordPort X) (p : AtWordPort X) :
    (draw μ f).real {p} = Probe.avg μ (fun i => if f i = p then 1 else 0) := by
  rw [Measure.real,draw,_root_.sum_apply,Probe.avg]
  rw [ENNReal.toReal_sum (fun i _ => by
    rw [_root_.smul_apply,smul_eq_mul]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))]
  apply Finset.sum_congr rfl
  intro i _
  rw [_root_.smul_apply,smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal (μ.nonneg i),
    Measure.dirac_apply' _ (measurableSet_singleton _)]
  by_cases h : f i = p <;> simp [Set.indicator,h]

theorem draw_witness (μ : Probe.Law I) (f : I → AtWordPort X) (p : AtWordPort X)
    (hp : 0 < (draw μ f).real {p}) : ∃ i, f i = p ∧ 0 < μ.w i := by
  rw [draw_point,Probe.avg] at hp
  by_contra! hn
  refine (not_le.mpr hp) (sum_nonpos fun i _ => ?_)
  by_cases h : f i = p
  · simpa [h] using hn i h
  · simp [h]

def uniformDraw (pad : X) (f : I → AtWordPort X) : Measure (AtWordPort X) :=
  if h : Nonempty I then
    let _ := h
    draw (Probe.uniform I) f
  else Measure.dirac (defaultWordPort pad)

instance uniformDraw_prob (pad : X) (f : I → AtWordPort X) :
    IsProbabilityMeasure (uniformDraw pad f) := by
  unfold uniformDraw
  split <;> infer_instance

def uniformPoint (f : I → AtWordPort X) (p : AtWordPort X) : ℝ :=
  if h : Nonempty I then
    let _ := h
    Probe.avg (Probe.uniform I) (fun i => if f i = p then 1 else 0)
  else 0

theorem uniformDraw_tendsto {J : ℕ → Type} [∀ n, Fintype (J n)]
    (pad : X) (f : (n : ℕ) → J n → AtWordPort X) (p : AtWordPort X)
    {b : ℝ} (hb : 0 < b)
    (h : Tendsto (fun n => uniformPoint (f n) p) atTop (𝓝 b)) :
    Tendsto (fun n => (uniformDraw pad (f n)).real {p}) atTop (𝓝 b) := by
  refine h.congr' ?_
  filter_upwards [h.eventually (lt_mem_nhds hb)] with n hn
  change 0 < uniformPoint (f n) p at hn
  by_cases hJ : Nonempty (J n)
  · rw [uniformPoint,dite_eq_left hJ,uniformDraw,dite_eq_left hJ]
    exact (draw_point _ _ _).symm
  · simp [uniformPoint,hJ] at hn

#print axioms draw_witness
#print axioms uniformDraw_tendsto
end Response.SATModel.EnergyBridge.WindowTrace
