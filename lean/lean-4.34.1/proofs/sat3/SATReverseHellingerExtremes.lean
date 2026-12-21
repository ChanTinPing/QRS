module

public import SATReverseHellingerPath
@[expose] public section

/-! A fractional physical path is monotone, possibly with alternating
sign. Its Bernoulli square-root distance is bounded by its two extremal
input endpoints, even when the random input is the atom at zero. -/
noncomputable section
open Set Real
namespace Response.SATModel.ReverseReport

theorem bernRootSq_symm (x y : ℝ) : bernRootSq x y=bernRootSq y x := by
  unfold bernRootSq
  ring

theorem bernRootSq_mono_twoEnds {l a b h : ℝ} (hl : l≤a) (hm : a≤b)
    (hh : b≤h) : bernRootSq a b≤bernRootSq l h := by
  have h1 : √b-√a≤√h-√l :=
    sub_le_sub (Real.sqrt_le_sqrt hh) (Real.sqrt_le_sqrt hl)
  have h1n := sub_nonneg.mpr (Real.sqrt_le_sqrt hm)
  have h2 : √(1-a)-√(1-b)≤√(1-l)-√(1-h) :=
    sub_le_sub (Real.sqrt_le_sqrt (sub_le_sub_left hl _))
      (Real.sqrt_le_sqrt (sub_le_sub_left hh _))
  have h2n := sub_nonneg.mpr (Real.sqrt_le_sqrt (sub_le_sub_left hm 1))
  have h := add_le_add (pow_le_pow_left₀ h1n h1 2) (pow_le_pow_left₀ h2n h2 2)
  convert h using 1 <;> unfold bernRootSq <;> ring

theorem bernRootSq_from_monotone {F : ℝ → ℝ} (h : MonotoneOn F (Icc (0:ℝ) 1))
    {a b : ℝ} (ha : a∈Icc (0:ℝ) 1) (hb : b∈Icc (0:ℝ) 1) :
    bernRootSq (F a) (F b)≤bernRootSq (F 0) (F 1) := by
  have h0 : (0:ℝ)∈Icc 0 1 := ⟨le_rfl,zero_le_one⟩
  have h1 : (1:ℝ)∈Icc 0 1 := ⟨zero_le_one,le_rfl⟩
  rcases le_total a b with hab|hba
  · exact bernRootSq_mono_twoEnds (h h0 ha ha.1) (h ha hb hab) (h hb h1 hb.2)
  · rw [bernRootSq_symm (F a)]
    exact bernRootSq_mono_twoEnds (h h0 hb hb.1) (h hb ha hba) (h ha h1 ha.2)

theorem bernRootSq_from_antitone {F : ℝ → ℝ} (h : AntitoneOn F (Icc (0:ℝ) 1))
    {a b : ℝ} (ha : a∈Icc (0:ℝ) 1) (hb : b∈Icc (0:ℝ) 1) :
    bernRootSq (F a) (F b)≤bernRootSq (F 0) (F 1) := by
  have h0 : (0:ℝ)∈Icc 0 1 := ⟨le_rfl,zero_le_one⟩
  have h1 : (1:ℝ)∈Icc 0 1 := ⟨zero_le_one,le_rfl⟩
  rw [bernRootSq_symm (F 0)]
  rcases le_total a b with hab|hba
  · rw [bernRootSq_symm (F a)]
    exact bernRootSq_mono_twoEnds (h hb h1 hb.2) (h ha hb hab) (h h0 ha ha.1)
  · exact bernRootSq_mono_twoEnds (h ha h1 ha.2) (h hb ha hba) (h h0 hb hb.1)

#print axioms bernRootSq_from_monotone
#print axioms bernRootSq_from_antitone
end Response.SATModel.ReverseReport

