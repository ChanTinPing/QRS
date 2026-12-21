module

public import TerminalEdgeMassNativePrefixLinearGainGrid
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Real Finset Filter JSP960.BookPrivateCavity JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.IntegerCut JSP960.BookJointSurvival.Timeline
open scoped BigOperators Topology
noncomputable section

private theorem le_two_truncations (f x y z : ℝ) (hy : 0≤y) (hz : 0≤z)
    (h₀ : 0≤f) (hf : f≤x) (h : f≤y+z) : f≤min x y+min x z := by
  by_cases hx : 0≤x
  · by_cases hxy : x≤y <;> by_cases hxz : x≤z
    · rw [min_eq_left hxy,min_eq_left hxz]; linarith
    · rw [min_eq_left hxy,min_eq_right (le_of_not_ge hxz)]; linarith
    · rw [min_eq_right (le_of_not_ge hxy),min_eq_left hxz]; linarith
    · rwa [min_eq_right (le_of_not_ge hxy),min_eq_right (le_of_not_ge hxz)]
  · exact False.elim (hx (h₀.trans hf))

theorem degree_gate_mixed_actual_prefix_grid (n : ℕ) (hn : 12≤n)
    (c ν a : ℝ) (hc : 0≤c) (ha : 0≤a) (ha' : a≤1/10) (f : ℕ→ℝ) :
    let N := (n:ℝ)
    let C := c*N^ν
    let p := sharedBFLp n
    let E := nativeDegreeGridEarly n
    let H := lowerCommonSteps n
    (∀ i<E,f i≤C/(N*√N*(p i)^3)) →
    (∀ i∈Ico E H,0≤f i ∧ f i≤C*√N*(p i)^2 ∧
      f i≤C/(N^2*√N*(p i)^5)+C*N^(-a)/(N^2*(p i)^4)) →
    (∑ i∈range H,f i)≤4*c*N^(17/14+ν:ℝ)+3*c*N^(5/4-a/2+ν:ℝ) := by
  intro N C p E H hEarly hLate
  let J := degreeGateScalarGainCut n
  let K := actualCut (1/12-a/6) n
  let l₀ (i : ℕ) := C/(N*√N*(p i)^3)
  let l₁ (i : ℕ) := C/(N^2*√N*(p i)^5)
  let l₂ (i : ℕ) := C*N^(-a)/(N^2*(p i)^4)
  let r (i : ℕ) := C*√N*(p i)^2
  let u (i : ℕ) := min (r i) (l₁ i)
  let v (i : ℕ) := min (r i) (l₂ i)
  have hC : 0≤C := by dsimp [C]; positivity
  have hJH : J≤H := degree_gate_actual_cut_antitone (by omega) (by norm_num [sharedCutEta])
  have hKH : K≤H := degree_gate_actual_cut_antitone (by omega) (by norm_num [sharedCutEta]; linarith)
  have hEJ : E≤J := degree_gate_actual_cut_antitone (by omega) (by norm_num)
  have hEH := hEJ.trans hJH
  have hp (i : ℕ) (hi : i<H) : 0<p i := native_degree_grid_p_pos hn hi.le
  have hUV (i : ℕ) (hi : i<H) : 0≤l₁ i ∧ 0≤l₂ i ∧ 0≤r i := by
    have := hp i hi
    dsimp only [l₁,l₂,r]
    exact ⟨by positivity,by positivity,by positivity⟩
  have hL (i : ℕ) (hi : i∈Ico E H) : f i≤u i+v i := by
    obtain ⟨h0,h1,h2⟩ := hLate i hi
    have hh := hUV i (mem_Ico.mp hi).2
    exact le_two_truncations _ _ _ _ hh.1 hh.2.1 h0 h1 h2
  have hU : (∑ i∈Ico E H,u i)≤(∑ i∈Ico E J,l₁ i)+(∑ i∈Ico J H,r i) := by
    rw [←sum_Ico_consecutive _ hEJ hJH]
    exact add_le_add (sum_le_sum fun i _=>min_le_right _ _) (sum_le_sum fun i _=>min_le_left _ _)
  have hV : (∑ i∈Ico E H,v i)≤(∑ i∈range K,l₂ i)+(∑ i∈Ico K H,r i) := by
    refine (sum_le_sum_of_subset_of_nonneg (fun i hi=>mem_range.mpr (mem_Ico.mp hi).2)
      (fun i hi _=>by
        have hh := hUV i (mem_range.mp hi)
        exact le_min hh.2.2 hh.2.1)).trans ?_
    rw [←sum_range_add_sum_Ico _ hKH]
    exact add_le_add (sum_le_sum fun i _=>min_le_right _ _) (sum_le_sum fun i _=>min_le_left _ _)
  have hA := degree_gate_scalar_gain_grid_sums n hn c ν hc
  have hB := degree_gate_linear_gain_grid n hn c ν a hc ha ha'
  rw [←sum_range_add_sum_Ico _ hEH]
  have h1 := sum_le_sum (s:=range E) (f:=f) (g:=l₀) (fun i hi=>hEarly i (mem_range.mp hi))
  have h2 := sum_le_sum hL
  rw [sum_add_distrib] at h2
  linarith only [h1,h2,hU,hV,hA,hB]

#print axioms degree_gate_mixed_actual_prefix_grid

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
