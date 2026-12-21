module

public import Response.SAT.ModeLimit
public import Response.SAT.Pay
@[expose] public section
open Real Set MeasureTheory Filter
open scoped Topology
noncomputable section
namespace Response.SAT.Reflection
variable {ι : Type} {H : ℝ → ι → ι → ℝ} {p : ℕ → Modes ι}

theorem integral_approx (hp : ∀ n, Fits H (n+1) (p n)) (a b : ι)
    (hc : ContinuousOn (fun t => H t a b) unit) {w : ℝ → ℝ} (hw : Continuous w)
    (hb : ∀ t ∈ unit, |w t| ≤ 1) :
    Tendsto (fun n => ∫ t in (0:ℝ)..1, w t*(p n).value t a b) atTop
      (𝓝 (∫ t in (0:ℝ)..1, w t*H t a b)) := by
  simp only [intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo]
  refine tendsto_integral_of_dominated_convergence (fun _ => budget H a b)
    (fun n => (hw.mul ((p n).cont a b)).aestronglyMeasurable) (integrable_const _) ?_ ?_
  · intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hu := Ioo_subset_Icc_self ht
    rw [norm_eq_abs,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hb t hu)).trans
      (((p n).bound a b hu).trans ((hp n).cap a b))
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact (approx hp a b hc ht).const_mul _

variable {a b r θ η : ℝ}

theorem Price.matrix [Fintype ι] (h : Price a b r θ η) (s : ℝ) (hh : Hankel H)
    (hc : ∀ i j, ContinuousOn (fun t => H t i j) unit) (i j : ι) :
    (∫ t in (0:ℝ)..1, (1-t)*H t i i) +
      2*s*(∫ t in (0:ℝ)..1, H t i j) ≤
    a*H 0 i i + b*(∫ t in (0:ℝ)..1, H t i i) +
      s^2/r*(θ*H 0 j j + η*H 1 j j) := by
  choose p hp using fun n => hh.fit (Nat.succ_pos n)
  have he (k : ι) : Tendsto (fun n => ∫ t in (0:ℝ)..1, (p n).value t i k) atTop
      (𝓝 (∫ t in (0:ℝ)..1, H t i k)) := by
    simpa only [one_mul] using integral_approx hp i k (hc i k)
      (continuous_const (y := (1:ℝ))) (by simp)
  have ht := integral_approx hp i i (hc i i)
    (show Continuous (fun t : ℝ => 1-t) by fun_prop)
    (fun t ht => by rw [abs_of_nonneg (sub_nonneg.mpr ht.2)]; exact sub_le_self _ ht.1)
  apply le_of_tendsto_of_tendsto' (ht.add ((he j).const_mul (2*s)))
    ((tendsto_const_nhds.add ((he i).const_mul b)).add tendsto_const_nhds)
  intro n
  apply (h.finite s (p n) i j).trans
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left ((hp n).left i) h.start) le_rfl)
    (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left ((hp n).left j) h.left.le)
      (mul_le_mul_of_nonneg_left ((hp n).right j) h.right.le))
      (div_nonneg (sq_nonneg _) h.strict.le))
end Response.SAT.Reflection
#print axioms Response.SAT.Reflection.Price.matrix
