module

public import ERHistoryDegree
@[expose] public section

/-! Bounded tests of reports at a public degree and at a random
physical port may use the finite mean table. The test can be chosen
after observing the compressed alphabet. -/
noncomputable section
namespace Response.ERLower.WordKernel
open MeasureTheory Real Filter Finset Response.ER Response.ER.Profile Response.ER.Probe Macro
open scoped Classical Topology

variable {l k : ℕ} {d : ℝ} (hd : 0 < d) (hk : 2 ≤ k) (H : History l)

abbrev Letters := Stock.Live hd (stars hk H.ν H.U H.build)
abbrev actual := Stock.compress hd (stars hk H.ν H.U H.build)

theorem public_test (f : ∀ j, Star l (Letters hd hk H) k j → ℝ)
    (bd : ∀ j w, |f j w| ≤ 1) :
    |avg (tag hd l) (fun j => avg (actual hd hk H j) (f j)) -
      avg (tag hd l) (fun j => avg (proxyStock hk H hd j) (f j))| ≤
        publicError hd hk 1 H := by
  simp only [publicError,avg,← sum_sub_distrib,← mul_sub,one_pow,one_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  rw [abs_mul,abs_of_nonneg ((tag hd l).nonneg j),sum_sub_distrib]
  exact mul_le_mul_of_nonneg_left (compressed_test hk H hd j (f j) (bd j))
    ((tag hd l).nonneg j)

theorem marginal_avg {A : Type} [Fintype A] (S : Stars l A k) (f : A → ℝ) :
    avg (marginal hd S) f = avg (tag hd l) (fun j =>
      avg (S j) (fun w => (∑ b, f (w b).tag)/((j.val:ℝ)+1))) := by
  let g (j : Macro.Z l) (w : Star l A k j) (a : A) :=
    ∑ b, if (w b).tag = a then f a else 0
  have eq (a : A) : (marginal hd S).w a * f a = palm hd S (fun j w => g j w a) := by
    change supply hd S a * f a = _
    rw [mul_comm,supply,← palm_scale]
    simp only [g,mul_sum,mul_ite,mul_one,mul_zero]
  rw [avg]
  simp_rw [eq]
  rw [← palm_sum]
  apply congrArg (palm hd S)
  funext j w
  unfold g
  rw [sum_comm]
  simp

theorem marginal_test (f : Letters hd hk H → ℝ) (bd : ∀ a, |f a| ≤ 1) :
    |avg (marginal hd (actual hd hk H)) f - avg (marginal hd (proxyStock hk H hd)) f| ≤
      publicError hd hk 1 H := by
  rw [marginal_avg,marginal_avg]
  apply public_test
  intro j w
  rw [abs_div,abs_of_pos (by positivity : 0 < (j.val:ℝ)+1),div_le_iff₀ (by positivity)]
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun b _ => bd (w b).tag).trans_eq
    (by simp))

variable (size : 100000000000001 ≤ k) (hl : 129 ≤ log k)
    (hw : d ∈ Set.Icc (ER.left k) (ER.right k))
    (D : ℕ → ℕ) (grows : Tendsto D atTop atTop)

include size hl hw grows in
theorem marginal_limit
    (f : ∀ l, Letters hd hk (chosen hd hk D l) → ℝ) (bd : ∀ l a, |f l a| ≤ 1) :
    Tendsto (fun l =>
      avg (marginal hd (population hd hk D l)) (f l) -
        avg (marginal hd (proxyStock hk (chosen hd hk D l) hd)) (f l)) atTop (𝓝 0) := by
  refine squeeze_zero_norm (fun l => ?_) (publicError_limit hd hk size hl hw D grows 1)
  rw [Real.norm_eq_abs]
  exact marginal_test hd hk _ _ (bd l)

#print axioms marginal_limit
end Response.ERLower.WordKernel
