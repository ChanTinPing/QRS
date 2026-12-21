module

public import SATDotMomentPanels
@[expose] public section

/-! Soundness of one small-integer corner comparison from the strongly
certified .299 adaptive grid. The common scales are kept visible. -/
noncomputable section
namespace Response.SATSign.DotMoment

theorem small_corner_sound
    {p x up d slope dot : ℤ}
    (h : ((up-d-1507200)*1000000000 - (634769448*dot)/100000000)*
      3367254360064 ≤ slope*(p-x)*1000000000) :
    (up:ℝ)/10^9 - (634769448/10^8)*((dot:ℝ)/10^18) ≤
      (d:ℝ)/10^9 + ((slope:ℝ)/10^9)*(((p:ℝ)-(x:ℝ))/3367254360064) + 0.0015072 := by
  let f : ℤ := (634769448*dot)/100000000
  have hs : ((up:ℝ)-(d:ℝ)-1507200)*1000000000-(f:ℝ) ≤
      (slope:ℝ)*((p:ℝ)-(x:ℝ))*1000000000/3367254360064 := by
    apply (le_div_iff₀ (by norm_num)).2
    exact_mod_cast h
  have hd : (f:ℝ)*100000000 ≤ (634769448:ℝ)*(dot:ℝ) := by
    exact_mod_cast Int.ediv_mul_le (634769448*dot) (show (100000000:ℤ) ≠ 0 by decide)
  norm_num at hs hd ⊢
  linarith only [hs,hd]

#print axioms small_corner_sound
end Response.SATSign.DotMoment

