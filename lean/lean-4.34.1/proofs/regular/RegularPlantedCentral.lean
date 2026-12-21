module

public import RegularPlantedSingle
@[expose] public section

/-! Exact support and coordinatewise bounds on the full word alphabet. -/
open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace Response.Regular.PairingLimit.Planted
open Marked

variable {N k d : ℕ} {p : ℝ} {η : ℕ → ℝ}
    {s : Star k (d+1) → ℕ} {t : Star k (d+1) × Star k (d+1) → ℕ}

private theorem off (w : Star k (d+1)) (hw : w ∉ Set.range (wordEmbedding k d)) :
    starLaw p w = 0 := by
  rw [starLaw,ite_eq_right (fun h => hw ⟨⟨w,h⟩,rfl⟩),zero_div]

private theorem pos (g : FixedInput (Fin k) d p) (x : GoodWord (Fin k) (d+1)) :
    0 < starLaw p x.val := by
  rw [starLaw,ite_eq_left x.property]
  exact div_pos (prod_pos fun _ _ => g.letter _) g.star_pos

theorem single_close (hs : singleTilt k d p η N s ≠ 0) (hη : 0 ≤ η N) (w : Star k (d+1)) :
    |(s w:ℝ) / N - starLaw p w| ≤ η N := by
  obtain ⟨z,c⟩ := windowTilt_support _ _ _ _ hs
  by_cases hw : w ∈ Set.range (wordEmbedding k d)
  · obtain ⟨x,rfl⟩ := hw
    exact (Mesh.Chart.mem.mp c).2 x
  rw [z _ hw,off _ hw]
  simpa using hη

theorem pair_close (ht : pairTilt k d p η N t ≠ 0) (hη : 0 ≤ η N)
    (w : Star k (d+1) × Star k (d+1)) :
    |(t w:ℝ) / N - replica (starLaw p) w| ≤ η N := by
  obtain ⟨z,c⟩ := windowTilt_support _ _ _ _ ht
  by_cases hw : w ∈ Set.range (wordsEmbedding k d)
  · obtain ⟨x,rfl⟩ := hw
    exact (Mesh.Chart.mem.mp c).2 x
  have e : replica (starLaw p) w = 0 := by
    by_cases h : w.1 ∈ Set.range (wordEmbedding k d)
    · have h' : w.2 ∉ Set.range (wordEmbedding k d) := by
        rintro ⟨y,hy⟩
        obtain ⟨x,hx⟩ := h
        exact hw ⟨(x,y),Prod.ext hx hy⟩
      rw [replica,off _ h',mul_zero]
    rw [replica,off _ h,zero_mul]
  rw [z _ hw,e]
  simpa using hη

theorem single_zero (g : FixedInput (Fin k) d p) (hs : singleTilt k d p η N s ≠ 0)
    (w : Star k (d+1)) (h : starLaw p w = 0) : s w = 0 := by
  refine (windowTilt_support _ _ _ _ hs).1 _ ?_
  rintro ⟨x,rfl⟩
  exact (pos g x).ne' h

theorem pair_zero (g : FixedInput (Fin k) d p) (ht : pairTilt k d p η N t ≠ 0)
    (w : Star k (d+1) × Star k (d+1)) (h : replica (starLaw p) w = 0) : t w = 0 := by
  refine (windowTilt_support _ _ _ _ ht).1 _ ?_
  rintro ⟨x,rfl⟩
  exact (mul_pos (pos g x.1) (pos g x.2)).ne' h

theorem single_central (k d : ℕ) (p : ℝ) (η : ℕ → ℝ)
    (hnn : ∀ᶠ n in admissible (d+1), 0 ≤ η n)
    (small : Tendsto η (admissible (d+1)) (𝓝 0)) :
    Central (d:=d+1) (singleTilt k d p η) (starLaw p) := by
  intro w ε hε
  filter_upwards [small.eventually (gt_mem_nhds hε),hnn] with n hn hη y hy
  exact (single_close hy hη w).trans_lt hn

theorem pair_central (k d : ℕ) (p : ℝ) (η : ℕ → ℝ)
    (hnn : ∀ᶠ n in admissible (d+1), 0 ≤ η n)
    (small : Tendsto η (admissible (d+1)) (𝓝 0)) :
    Central (d:=d+1) (pairTilt k d p η) (replica (starLaw p)) := by
  intro w ε hε
  filter_upwards [small.eventually (gt_mem_nhds hε),hnn] with n hn hη y hy
  exact (pair_close hy hη w).trans_lt hn

end Response.Regular.PairingLimit.Planted
