module

public import Response.Zigzag.Gain
public import Response.Zigzag.Options
public import Response.Zigzag.Drift
@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace Response.Zigzag
variable {n b : ℕ}

def readout (w : Finset (Label n b) → ℝ) (G : Graph n) := value w (seen G b)

theorem matching_interval {w : Finset (Label n b) → ℝ} (h : Packing (cand n b) w)
    (A : Finset (Graph n)) (m : ℕ) {r z t : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) (ht : 0 ≤ t)
    (hm : ∀ G ∈ A, ∀ T ⊆ seen G b, w T ≠ 0 →
      m + count b G ≤ (n-(used T).card).choose b)
    (hw : ∀ G ∈ A, ∀ T ⊆ seen G b, w T ≠ 0 → ∀ i : Label n b, i ∉ seen G b →
      Disjoint i.val (used T) → r * w T ≤ w (insert i T)) :
    ((hits (readout w) A z t).card * (m * r / 2))^2 ≤
    ((t+1)*Fintype.card (Graph n))^2 * ∑ i : Label n b, ∑ j, overlap i j := by
  apply interval (readout w) A ht (by positivity)
  · exact fun G i => h.increasing ((subset_insert _ _).trans (seen_plant G i))
  intro G hG
  apply h.gain (fun i => seen (plant G i) b) (options G) m hr hr'
  · intro i
    have hi := seen_plant G i
    simp only [insert_subset_iff] at hi ⊢
    exact hi
  · exact fun T i hi => (mem_sdiff.mp hi).2
  · intro T hT hn
    exact le_trans (by have := hm G hG T (mem_powerset.mp hT) hn; omega)
      (num_options G T)
  intro T hT i hi
  by_cases hz : w T = 0
  · rw [hz,mul_zero]
    exact h.nn _
  obtain ⟨hf,he⟩ := mem_sdiff.mp hi
  refine (hw G hG T (mem_powerset.mp hT) hz i he (mem_filter.mp hf).2).trans_eq ?_
  congr 1
  ext
  simp
end Response.Zigzag
