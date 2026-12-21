module

public import Response.Regular.LiftedMiddle
@[expose] public section

open Finset Real Response.ER Response.ER.Warning
open scoped Classical
noncomputable section
namespace Response.Regular

variable {V I : Type} [Fintype V] {k n : ℕ} {δ t : ℝ}

def colourTest (i : Fin k) (_ : V) (c : Fin k) : ℝ := if c = i then 1 else 0

def MeanBalance (G : Net I V) (m : I → Option (Fin k)) (n : ℕ) (δ t : ℝ) :=
  ∀ i : Fin k,
    |((k:ℝ)/Fintype.card V) * (∑ v, Balance.mean (G.observe m colourTest i v))-1| +
      ((k:ℝ)/Fintype.card V)*t ≤ min δ (1/((n:ℝ)+1))

theorem tested_projection {T C : Type} [Fintype T] [Fintype C]
    {G : Net I V} {m : I → Option C} {f : V → C} {F : T → V → C → ℝ}
    (h : f ∈ G.colours F t m) :
    ∃ w : G.Extensions m, w.val = f ∧
      ∀ i, |∑ v, Balance.centered (G.observe m F i v) w| ≤ t := by
  obtain ⟨w,hw,rfl⟩ := mem_image.mp h
  exact ⟨w,rfl,(mem_filter.mp hw).2⟩

theorem tested_frequency {G : Net I V} {m : I → Option (Fin k)} {f : V → Fin k}
    (mean : MeanBalance G m n δ t) (h : f ∈ G.colours colourTest t m) :
    closeFrequency k n δ f := by
  obtain ⟨w,rfl,hw⟩ := tested_projection h
  intro i
  let a := (k:ℝ)/Fintype.card V
  have nn : 0 ≤ a := by unfold a; positivity
  let y := ∑ v, Balance.mean (G.observe m colourTest i v)
  have e : |(histogram w.val i:ℝ)-y| ≤ t := by
    have b := hw i
    simp only [Balance.centered,sum_sub_distrib] at b
    rw [Profile.hist_sum]
    simp only [Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
    exact b
  have h1 := mul_le_mul_of_nonneg_left e nn
  rw [← abs_of_nonneg nn,← abs_mul,abs_of_nonneg nn] at h1
  rw [show lineMass k w.val i = a*(histogram w.val i:ℝ) by unfold lineMass a; ring]
  refine le_trans ?_ (mean i)
  have s := abs_add_le (a*y-1) (a*((histogram w.val i:ℝ)-y))
  rw [show a*y-1 + a*((histogram w.val i:ℝ)-y) = a*(histogram w.val i:ℝ)-1 by ring] at s
  exact s.trans (add_le_add le_rfl h1)

end Response.Regular
