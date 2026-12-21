module

public import Mathlib.Analysis.Normed.Group.Tannery
public import ERHistoryWords
@[expose] public section

/-! The word approximation error also vanishes after averaging over
the true truncated public degree. Any fixed exponential weight is
allowed, in particular any fixed polynomial in that degree. -/
noncomputable section
namespace Response.ERLower.WordKernel
open MeasureTheory Real Filter Finset Response.ER Response.ER.Profile Response.ER.Probe Macro
open scoped Classical Topology

variable {l k : ℕ} {d : ℝ} (hd : 0 < d) (hk : 2 ≤ k)

theorem wordErr_range (n : ℕ) (H : History l) :
    0 ≤ wordErr hk n H ∧ wordErr hk n H ≤ 2 := by
  let A (w : Word k n) (h : Fin n → H.J) (u : Inputs n) :=
    |(conditional hk u).w w - (conditional hk (lookup H h)).w w|
  have ca (w h) : Continuous (A w h) := ((word_cont hk w).sub continuous_const).abs
  have eq : wordErr hk n H = raw H.ν H.U (fun h u => ∑ w, A w h u) :=
    (raw_sum _ _ univ A ca).symm
  rw [eq]
  refine ⟨raw_nonneg _ _ (fun h u => sum_nonneg fun _ _ => abs_nonneg _),?_⟩
  refine le_trans (b:=raw H.ν H.U (fun (_ : Fin n → H.J) _ => 2)) ?_
    (le_of_eq (raw_const _ _ _))
  apply raw_mono _ _ (fun h => continuous_finsetSum _ fun w _ => ca w h)
    (fun _ => continuous_const)
  intro h u
  refine le_trans (b:=∑ w, ((conditional hk u).w w + (conditional hk (lookup H h)).w w)) ?_ ?_
  · apply sum_le_sum
    intro w _
    exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (Probe.Law.nonneg _ _),
      abs_of_nonneg (Probe.Law.nonneg _ _)])
  rw [sum_add_distrib,Probe.Law.total,Probe.Law.total]
  norm_num

def publicError (C : ℝ) (H : History l) :=
  avg (tag hd l) (fun j => C^j.val * wordErr hk (j.val+1) H)

variable (size : 100000000000001 ≤ k) (hl : 129 ≤ log k)
    (hw : d ∈ Set.Icc (ER.left k) (ER.right k))
    (D : ℕ → ℕ) (grows : Tendsto D atTop atTop)

include size hl hw grows in
theorem publicError_limit (C : ℝ) :
    Tendsto (fun l => publicError hd hk C (chosen hd hk D l)) atTop (𝓝 0) := by
  let a (l j : ℕ) := poissonMass d j * C^j * wordErr hk (j+1) (chosen hd hk D l)
  have lim (j) : Tendsto (fun l => a l j) atTop (𝓝 0) := by
    simpa [a] using (wordErr_limit hd hk size hl hw D grows (j+1)).const_mul
      (poissonMass d j * C^j)
  let b (l j : ℕ) := if j ≤ l then a l j else 0
  have point (j) : Tendsto (fun l => b l j) atTop (𝓝 0) := by
    refine (lim j).congr' ?_
    filter_upwards [eventually_ge_atTop j] with l hj
    simp [b,hj]
  have bd (l j) : ‖b l j‖ ≤ poissonMass d j * |C|^j * 2 := by
    have pos := mass_nonneg hd.le j
    unfold b
    split
    · unfold a
      rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_pow,abs_of_nonneg pos,
        abs_of_nonneg (wordErr_range _ _ _).1]
      exact mul_le_mul_of_nonneg_left (wordErr_range _ _ _).2 (by positivity)
    rw [norm_zero]
    positivity
  have main := tendsto_tsum_of_dominated_convergence
    ((poisson_pgf d |C|).mul_right 2).summable point (Eventually.of_forall bd)
  simp only [tsum_zero] at main
  have h := main.div (normalizer_tendsto hd) one_ne_zero
  rw [zero_div] at h
  refine h.congr fun l => ?_
  change (∑' j, b l j) / normalizer d l = _
  rw [tsum_eq_sum (s:=range (l+1)) (fun j hj => by
    have hn : ¬ j ≤ l := by simpa [Nat.lt_succ_iff] using hj
    simp [b,hn]),← Fin.sum_univ_eq_sum_range,sum_div]
  unfold publicError avg
  apply sum_congr rfl
  intro i _
  simp only [b,Nat.le_of_lt_succ i.isLt,↓reduceIte,a,tag]
  ring

#print axioms publicError_limit
end Response.ERLower.WordKernel
