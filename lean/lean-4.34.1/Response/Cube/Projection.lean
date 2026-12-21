module

public import Response.Cube.Execution
@[expose] public section

noncomputable section
open Set MeasureTheory
namespace Response.Cube.Ideal

open Forest

/-- Extra coordinates are allowed for older labels whose relative
order is known. They must leave the forest marginal unchanged. -/
structure Projection (d : ℕ) where
  n : ℕ
  X : Space
  draw : X.Ω → (sample d n).Ω
  law : Draw X (sample d n) draw
  prior : Set X.Ω
  measurable : MeasurableSet prior
  positive : 0 < X.μ.real prior
  independent : ∀ A : Set (sample d n).Ω, MeasurableSet A →
    X.μ.real (prior ∩ draw ⁻¹' A) = X.μ.real prior * (sample d n).μ.real A

namespace Projection
variable {d n : ℕ} (P : Projection d) {t : ℝ}

theorem active_meas (d n : ℕ) (t : ℝ) : MeasurableSet (active d n t) :=
  measurableSet_le measurable_fst measurable_const

theorem live_meas (d n : ℕ) (t : ℝ) : MeasurableSet (live d n t) :=
  (active_meas d n t).prod (active_meas d n t)

theorem accepted_meas (d n k : ℕ) (t : ℝ) : MeasurableSet (accepted d n k t) := by
  apply ((root d n).meas t).prod
  split
  · exact active_meas _ _ _
  · exact Tree.meas _ _

theorem rows_meas (d n : ℕ) : Measurable (@rowsOf d n) :=
  measurable_fst.snd.prodMk measurable_snd.snd

def start (ht : 0 < t) (hi : t ≤ 1) : Cell P.X where
  set := P.prior ∩ P.draw ⁻¹' live d P.n t
  meas := P.measurable.inter ((live_meas _ _ _).preimage P.law.measurable)
  pos := by
    rw [P.independent _ (live_meas _ _ _),
      live_mass d P.n ht.le hi]
    exact mul_pos P.positive (mul_pos ht ht)

theorem marginal (ht : 0 < t) (hi : t ≤ 1) {A : Set (sample d P.n).Ω}
    (ha : MeasurableSet A) :
    (P.start ht hi).chance (P.draw ⁻¹' A) = conditional t A := by
  change P.X.μ.real ((P.prior ∩ P.draw ⁻¹' live d P.n t) ∩ P.draw ⁻¹' A) /
    P.X.μ.real (P.prior ∩ P.draw ⁻¹' live d P.n t) = _
  rw [inter_assoc,← preimage_inter,P.independent _ ((live_meas _ _ _).inter ha),
    P.independent _ (live_meas _ _ _),mul_div_mul_left _ _ P.positive.ne']
  rfl

def task (hd : 4 ≤ d) (ht : 0 < t) (hi : t ≤ 1) (B k : ℕ) : Experiment P.X where
  success := P.draw ⁻¹' accepted d P.n k t
  excessive := P.draw ⁻¹' rowsOf ⁻¹' {x | B-3 ≤ counts hd ht hi x}
  sm := (accepted_meas _ _ _ _).preimage P.law.measurable
  em := ((counts_meas hd ht hi B).preimage (rows_meas _ _)).preimage P.law.measurable

theorem translate (hd : 4 ≤ d) (ht : 0 < t) (hi : t ≤ 1) (small : t^3 ≤ 1/2)
    {B k : ℕ} (large : 6 ≤ (B:ℝ)) (hk : 1 ≤ k) (hu : k ≤ 2)
    {T : Region d} {G : Objective d}
    (r : Runs (P.task hd ht hi B k) (clockSampling d t ht.le hi) G (P.start ht hi) T 0) :
    ∃ q : QueryTree d, admissible q ∧ q.ideal = (cavityR d t/t)^k ∧
      q.overflow ≤ 135*(2+d*t^3)^135/B ∧
      (∀ a, Path (clockSampling d t ht.le hi) T q a → G.paid a) ∧ sound G T q.real := by
  obtain ⟨z,hz,m⟩ := r.sim
  obtain ⟨q,v,a,b,s,c⟩ := compile_program ht.le hi m
  refine ⟨q,v,a.trans ?_,b.le.trans (hz.trans ?_),fun u h => by simpa using c u h,s⟩
  · exact (P.marginal ht hi (accepted_meas d P.n k t)).trans
      (exact_accept d P.n hk hu ht hi small)
  · apply le_trans (P.marginal ht hi ((counts_meas hd ht hi B).preimage
      (rows_meas d P.n))).le
    exact counts_cap hd ht hi small large _ (fun _ h => h.2)

end Projection
end Response.Cube.Ideal
