module

public import Response.Regular.Gauge
@[expose] public section

open Real
noncomputable section
namespace Response.Regular

/-- Joint masses x,y and oriented joint caps A,B. The opposite value
replaces A,B by B,A. Zero denominators use the real field convention. -/
def capped (x y A B : ℝ) := max (min (√x * √y) A) (x*y/B)

variable {x y A B : ℝ}

theorem capped_range (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (prod : x*y ≤ A*B) : 0 ≤ capped x y A B ∧ capped x y A B ≤ A := by
  refine ⟨le_max_of_le_right (by positivity),max_le (min_le_right _ _) ?_⟩
  rcases hb.eq_or_lt with e | p
  · rw [← e,div_zero]; exact ha
  · exact (div_le_iff₀ p).mpr prod

theorem capped_unchanged (hx : 0 ≤ x) (hy : 0 ≤ y)
    (a : √x * √y ≤ A) (b : √x * √y ≤ B) :
    capped x y A B = √x * √y := by
  rw [capped,min_eq_left a,max_eq_left]
  have g : 0 ≤ √x * √y := by positivity
  rcases (g.trans b).eq_or_lt with e | p
  · rw [← e,div_zero]; exact g
  · rw [div_le_iff₀ p]
    exact le_trans (le_of_eq (by rw [← pow_two,mul_pow,sq_sqrt hx,sq_sqrt hy]))
      (mul_le_mul_of_nonneg_left b g)

theorem capped_cut (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha : 0 ≤ A) (hb : 0 ≤ B)
    (prod : x*y ≤ A*B) (cut : A < √x * √y) :
    capped x y A B = A ∧ capped x y B A = x*y/A ∧ 0 < A := by
  have sq : (√x * √y)^2 = x*y := by rw [mul_pow,sq_sqrt hx,sq_sqrt hy]
  have p : 0 < A := by
    by_contra! e
    have z := le_antisymm e ha
    rw [z,zero_mul] at prod
    nlinarith
  refine ⟨le_antisymm (capped_range hx hy ha hb prod).2
    (le_max_of_le_left (le_min cut.le le_rfl)),?_,p⟩
  rw [capped,max_eq_right]
  exact (min_le_left _ _).trans ((le_div_iff₀ p).mpr (by nlinarith))

theorem capped_product (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (prod : x*y ≤ A*B) :
    capped x y A B * capped x y B A = x*y := by
  rcases lt_or_ge A (√x * √y) with a | a
  · obtain ⟨u,v,h⟩ := capped_cut hx hy ha hb prod a
    rw [u,v,mul_div_cancel₀ _ h.ne']
  rcases lt_or_ge B (√x * √y) with b | b
  · obtain ⟨u,v,h⟩ := capped_cut hx hy hb ha (by rwa [mul_comm B]) b
    rw [u,v,div_mul_cancel₀ _ h.ne']
  rw [capped_unchanged hx hy a b,capped_unchanged hx hy b a,← pow_two,mul_pow,
    sq_sqrt hx,sq_sqrt hy]

end Response.Regular
