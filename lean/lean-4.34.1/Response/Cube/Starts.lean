module

public import Response.Cube.Launch
@[expose] public section

noncomputable section
open Set MeasureTheory
namespace Response.Cube.Ideal
open Forest

def plain (d n : ℕ) : Projection d where
  n := n
  X := sample d n
  draw := id
  law := MeasurePreserving.id _
  prior := univ
  measurable := MeasurableSet.univ
  positive := by simp
  independent := by intro A _; simp

theorem plain_start {d n : ℕ} {t : ℝ} (ht : 0 < t) (hi : t ≤ 1) :
    ((plain d n).start ht hi).set = live d n t := univ_inter _

variable {d : ℕ} {K : Finset (Edge d)} {t : ℝ}

def remember (ρ : Ranking K) (n : ℕ) (ht : 0 < t) (hi : t ≤ 1) :
    Projection d where
  n := n
  X := pair (clocks K) (sample d n)
  draw := Prod.snd
  law := measurePreserving_snd
  prior := Clock.bin t ρ ×ˢ univ
  measurable := (Clock.bin_meas _ _).prod MeasurableSet.univ
  positive := by
    let : Nonempty (Ranking K) := ⟨ρ⟩
    rw [rect,Clock.bin_mass _ ht.le hi,probReal_univ,mul_one]
    positivity
  independent := by
    intro A _
    have h : (Clock.bin t ρ ×ˢ univ) ∩ Prod.snd ⁻¹' A = Clock.bin t ρ ×ˢ A := by
      ext x
      simp
    rw [h,rect,rect,probReal_univ,mul_one]

theorem remember_start (ρ : Ranking K) (n : ℕ) (ht : 0 < t) (hi : t ≤ 1) :
    ((remember ρ n ht hi).start ht hi).set = Clock.bin t ρ ×ˢ live d n t := by
  change (Clock.bin t ρ ×ˢ univ) ∩ Prod.snd ⁻¹' live d n t = _
  ext x
  simp

end Response.Cube.Ideal
