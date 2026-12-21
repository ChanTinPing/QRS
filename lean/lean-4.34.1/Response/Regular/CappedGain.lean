module

public import Response.Regular.Capped
@[expose] public section

open Real
noncomputable section
namespace Response.Regular

variable {x y A B : ℝ}

theorem cap_large_ratio (hx : 0 ≤ x) (hy : 0 ≤ y)
    (cut : 4*y < √x * √y) : 16*y ≤ x ∧ √x * √y ≤ x/4 := by
  have eq : (√x * √y)^2 = x*y := by rw [mul_pow,sq_sqrt hx,sq_sqrt hy]
  have u : 0 < √x * √y := by linarith
  have v : 16*y ≤ x := by
    by_contra! e
    nlinarith only [mul_le_mul_of_nonneg_right e.le hy,eq,
      mul_lt_mul_of_pos_right cut u,mul_le_mul_of_nonneg_left cut.le hy]
  refine ⟨v,le_of_mul_le_mul_right ?_ u⟩
  nlinarith only [mul_le_mul_of_nonneg_left cut.le hx,eq]

theorem capped_small (hx : 0 ≤ x) (hy : 0 ≤ y)
    (b : 4*y ≤ B) (cut : 4*y < √x * √y) :
    capped x y A B ≤ x/4 := by
  refine max_le ((min_le_left _ _).trans (cap_large_ratio hx hy cut).2) ?_
  rcases (show 0 ≤ B by linarith).eq_or_lt with z | p
  · rw [← z,div_zero]; positivity
  · exact (div_le_iff₀ p).mpr (by nlinarith)

theorem capped_dichotomy (hx : 0 ≤ x) (hy : 0 ≤ y)
    (a : 4*y ≤ A) (b : 4*y ≤ B) :
    (capped x y A B = √x*√y ∧ capped x y B A = √x*√y) ∨
    (16*y ≤ x ∧ capped x y A B ≤ x/4 ∧ capped x y B A ≤ x/4) := by
  by_cases e : 4*y < √x*√y
  · exact Or.inr ⟨(cap_large_ratio hx hy e).1,capped_small hx hy b e,capped_small hx hy a e⟩
  · have u := (not_lt.mp e).trans a
    have v := (not_lt.mp e).trans b
    exact Or.inl ⟨capped_unchanged hx hy u v,capped_unchanged hx hy v u⟩

theorem capped_gain (hx : 0 ≤ x) (hy : 0 ≤ y)
    (a : 4*y ≤ A) (b : 4*y ≤ B) :
    capped x y A B + capped x y B A + (√x-√y)^2/2 ≤ x+y := by
  rcases capped_dichotomy hx hy a b with ⟨u,v⟩ | ⟨_,u,v⟩
  · rw [u,v]
    nlinarith [sq_sqrt hx,sq_sqrt hy,sq_nonneg (√x-√y)]
  · nlinarith [sq_sqrt hx,sq_sqrt hy,mul_nonneg (sqrt_nonneg x) (sqrt_nonneg y)]

theorem soft_cap_distance (hx : 0 ≤ x) (hy : 0 ≤ y)
    (a : 4*y ≤ A) (b : 4*y ≤ B) :
    (√(capped x y A B) - √y)^2 ≤ (√x-√y)^2 := by
  have nn : 0 ≤ capped x y A B :=
    le_max_of_le_left (le_min (by positivity) (by linarith))
  rcases capped_dichotomy hx hy a b with ⟨u,_⟩ | ⟨h,v,_⟩
  · rw [u]
    rcases le_total x y with e | e
    · have l := sqrt_le_sqrt (show x ≤ √x*√y by
        nlinarith [sq_sqrt hx,mul_le_mul_of_nonneg_left (sqrt_le_sqrt e) (sqrt_nonneg x)])
      have g := sqrt_le_sqrt (show √x*√y ≤ y by
        nlinarith [sq_sqrt hy,mul_le_mul_of_nonneg_right (sqrt_le_sqrt e) (sqrt_nonneg y)])
      nlinarith
    · have l := sqrt_le_sqrt (show y ≤ √x*√y by
        nlinarith [sq_sqrt hy,mul_le_mul_of_nonneg_right (sqrt_le_sqrt e) (sqrt_nonneg y)])
      have g := sqrt_le_sqrt (show √x*√y ≤ x by
        nlinarith [sq_sqrt hx,mul_le_mul_of_nonneg_left (sqrt_le_sqrt e) (sqrt_nonneg x)])
      nlinarith
  · nlinarith only [sq_sqrt hx,sq_sqrt hy,sq_sqrt nn,h,v,hx,hy,
      mul_nonneg (sqrt_nonneg (capped x y A B)) (sqrt_nonneg y),sq_nonneg (√x-2*√y)]

end Response.Regular
