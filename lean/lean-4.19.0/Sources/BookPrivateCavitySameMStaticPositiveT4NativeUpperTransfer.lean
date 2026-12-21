module

public import BookPrivateCavitySameMStaticPositiveT4NativeFiniteTV
public import BookPrivateCavitySameMStaticPositiveT4FreeQuery
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open Filter JSP960.CodegreeMomentAssembly
open scoped Topology Classical
noncomputable section

theorem degree_cap_weightedTest_tendsto (k : ℝ) (hk : 0<k)
    (hTail : ∀ᶠ n : ℕ in atTop,prob (t4RankN n) (t4NativeDegreeUpperBad n)≤2*(n:ℝ)^(-k)) :
    Tendsto (fun n=>weightedTest (fullWeight (t4RankN n)) (t4NativeDegreeUpperBad n)) atTop (𝓝 0) := by
  have hEq (n : ℕ) : weightedTest (fullWeight (t4RankN n)) (t4NativeDegreeUpperBad n) =
      prob (t4RankN n) (t4NativeDegreeUpperBad n) := t4_weightedTest_fullWeight _ _
  simp_rw [hEq]
  have hz : Tendsto (fun n : ℕ=>2*(n:ℝ)^(-k)) atTop (𝓝 0) := by
    have H := ((tendsto_rpow_neg_atTop hk).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul (2:ℝ)
    simpa using H
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hz
    (Eventually.of_forall (fun n=>Finset.sum_nonneg (fun r hr=>mul_nonneg ((t4RankN n).weight_nonneg r hr)
      (by cases h : t4NativeDegreeUpperBad n r <;> simp [bit,h])))) hTail
end
end JSP960.BookPrivateCavity.SameM
