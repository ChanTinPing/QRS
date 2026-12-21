module

public import Response.Regular.PinRule
public import Response.Regular.Changes
@[expose] public section

noncomputable section
namespace Response.Regular
variable {C : Type*} [Fintype C] [DecidableEq C] {d : ℕ}

def alternatives (a : Option C) := (hardSet C).erase a

def StarCode (ι : Type) : Option C → Type _
  | none => Finset (Option C)
  | some _ => Option C → PinCode ι

def starRule (ι : Type) [Fintype ι] [DecidableEq ι] (a : Option C) :
    PinRule ι (Option C) (StarCode ι a) := by
  cases a with
  | none => exact softRule (hardSet C)
  | some c => exact hardRule (alternatives (some c)) (alternatives (some c))

theorem star_event (x : Fin d → Option C) (a : Option C) :
    (starRule (Fin d) a).event x * (∏ i, if allowed a (x i) then (1:ℝ) else 0) =
      if gives x a then 1 else 0 := by
  cases a with
  | none =>
    rw [show (∏ i, if allowed (none : Option C) (x i) then (1:ℝ) else 0) = 1 by simp [allowed],mul_one]
    rfl
  | some c =>
    change (if alternatives (some c) ⊆ Finset.univ.image x then (1:ℝ) else 0) *
      (∏ i, if allowed (some c) (x i) then (1:ℝ) else 0) =
      if absent (hardSet C) x = {some c} then 1 else 0
    by_cases h : ∀ i, x i ≠ some c
    · have l : alternatives (some c) ⊆ Finset.univ.image x ↔ absent (hardSet C) x = {some c} := by
        constructor
        · intro u
          ext b
          simp only [absent,Finset.mem_sdiff,Finset.mem_singleton]
          constructor
          · intro g
            by_contra e
            exact g.2 (u (Finset.mem_erase.mpr ⟨e,g.1⟩))
          · rintro rfl
            exact ⟨by simp [hardSet],by simp [h]⟩
        · intro u b v
          obtain ⟨i,j⟩ := Finset.mem_erase.mp v
          by_contra g
          have e : b ∈ absent (hardSet C) x := Finset.mem_sdiff.mpr ⟨j,g⟩
          rw [u] at e
          exact i (Finset.mem_singleton.mp e)
      simp [l,allowed,h]
    · push Not at h
      obtain ⟨i,e⟩ := h
      have u : absent (hardSet C) x ≠ {some c} := by
        intro t
        have m : some c ∈ absent (hardSet C) x := by simp [t]
        exact (Finset.mem_sdiff.mp m).2 (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,e⟩)
      have z : (∏ j, if allowed (some c) (x j) then (1:ℝ) else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by simp [allowed,e])
      simp [u,z]

end Response.Regular
