module

public import CriticalQueryTrueResidualForestProductMean
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset
noncomputable section

/-- Ordered forest encoded by the first root's children and its subsequent roots. -/
inductive ForestShape
  | nil
  | cons (children siblings : ForestShape)

variable {X : Type*}

def forestExpect (H : Finset X) (w f : X → ℝ) : ℝ := ∑ x ∈ H, w x * f x

/-- Forest homomorphism mass with a common parent at `x`. Repetitions and extra
adjacencies are allowed here and are paid by the separate obstruction bound. -/
def forestRaw (H : Finset X) (P : X → X → ℝ) (phi : ForestShape → X → ℝ) :
    ForestShape → X → ℝ
  | .nil => fun _ => 1
  | .cons c s => fun x =>
      forestExpect H (P x) (fun y => phi c y * forestRaw H P phi c y) *
        forestRaw H P phi s x

/-- Exact dynamic normalization: scalar tree masses propagate independently of
the residual child messages. This is pointwise, before a root distribution
or any conditioning on induced nonedges is applied. -/
def forestScaled (H : Finset X) (w : X → ℝ) (P : X → X → ℝ) (phi : ForestShape → X → ℝ) :
    ForestShape → ℝ × (X → ℝ)
  | .nil => (1, fun _ => 1)
  | .cons c s =>
    let c' := forestScaled H w P phi c
    let s' := forestScaled H w P phi s
    let psi := fun y => phi c y * c'.2 y
    let z := forestExpect H w psi
    (c'.1 * s'.1 * z, fun x => forestExpect H (P x) psi / z * s'.2 x)

private theorem forest_scaled_pos (H : Finset X) (w : X → ℝ) (P : X → X → ℝ)
    (phi : ForestShape → X → ℝ) (hw : ∀ y ∈ H, 0 ≤ w y) (hw1 : ∑ y ∈ H, w y = 1)
    (hP : ∀ x, ∀ y ∈ H, 0 ≤ P x y) (hP1 : ∀ x, ∑ y ∈ H, P x y = 1)
    (hphi : ∀ (t : ForestShape), ∀ y ∈ H, 0 < phi t y) (t : ForestShape) :
    0 < (forestScaled H w P phi t).1 ∧ ∀ x, 0 < (forestScaled H w P phi t).2 x := by
  have hAvg : ∀ a : X → ℝ, (∀ y ∈ H, 0 ≤ a y) → (∑ y ∈ H, a y = 1) →
      ∀ f : X → ℝ, (∀ y ∈ H, 0 < f y) → 0 < forestExpect H a f := by
    intro a ha ha1 f hf
    unfold forestExpect
    apply sum_pos'
    · exact fun y hy => mul_nonneg (ha y hy) (hf y hy).le
    · by_contra! hn
      have hz : ∀ y ∈ H, a y = 0 := by
        intro y hy
        have hprod := hn y hy
        exact le_antisymm (nonpos_of_mul_nonpos_left hprod (hf y hy)) (ha y hy)
      have : (∑ y ∈ H, a y) = 0 := sum_eq_zero hz
      linarith
  induction t with
  | nil => simp [forestScaled]
  | cons c s hc hs =>
      let psi := fun y => phi c y * (forestScaled H w P phi c).2 y
      have hp : ∀ y ∈ H, 0 < psi y := fun y hy => mul_pos (hphi c y hy) (hc.2 y)
      have hz := hAvg w hw hw1 psi hp
      exact ⟨mul_pos (mul_pos hc.1 hs.1) hz,
        fun x => mul_pos (div_pos (hAvg (P x) (hP x) (hP1 x) psi hp) hz) (hs.2 x)⟩

theorem forest_raw_eq_scaled (H : Finset X) (w : X → ℝ) (P : X → X → ℝ)
    (phi : ForestShape → X → ℝ) (hw : ∀ y ∈ H, 0 ≤ w y) (hw1 : ∑ y ∈ H, w y = 1)
    (hP : ∀ x, ∀ y ∈ H, 0 ≤ P x y) (hP1 : ∀ x, ∑ y ∈ H, P x y = 1)
    (hphi : ∀ (t : ForestShape), ∀ y ∈ H, 0 < phi t y) (t : ForestShape) (x : X) :
    forestRaw H P phi t x =
      (forestScaled H w P phi t).1 * (forestScaled H w P phi t).2 x := by
  induction t generalizing x with
  | nil => simp [forestRaw, forestScaled]
  | cons c s hc hs =>
      let c' := forestScaled H w P phi c
      let s' := forestScaled H w P phi s
      let psi := fun y => phi c y * c'.2 y
      let z := forestExpect H w psi
      have hz : z ≠ 0 := by
        have Hpos := (forest_scaled_pos H w P phi hw hw1 hP hP1 hphi (.cons c s)).1
        change 0 < c'.1 * s'.1 * z at Hpos
        intro h
        simp [h] at Hpos
      change forestExpect H (P x) (fun y => phi c y * forestRaw H P phi c y) *
        forestRaw H P phi s x = (c'.1 * s'.1 * z) * (forestExpect H (P x) psi / z * s'.2 x)
      have he : forestExpect H (P x) (fun y => phi c y * forestRaw H P phi c y) =
          c'.1 * forestExpect H (P x) psi := by
        unfold forestExpect
        rw [mul_sum]
        apply sum_congr rfl
        intro y _
        change P x y * (phi c y * forestRaw H P phi c y) = _
        rw [hc]
        change _ * (phi c y * (c'.1 * c'.2 y)) = c'.1 * (_ * (phi c y * c'.2 y))
        ring
      rw [he, hs]
      change (c'.1 * forestExpect H (P x) psi) * (s'.1 * s'.2 x) = _
      field_simp; ring

end
end JSP960.CriticalQuery.FixedSample
