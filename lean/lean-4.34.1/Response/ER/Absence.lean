module

public import Response.ER.Letters
@[expose] public section
open Finset Real
noncomputable section
namespace Response.ER.Channel
variable {k : ℕ} (ps : List (Letter k)) (a b : Fin k)

theorem A_nn : 0 ≤ A ps a := nn ps (by intro; split <;> simp)
theorem C_nn : 0 ≤ C ps a b := nn ps (by intro; split <;> simp)
theorem X_nn : 0 ≤ X ps a := nn ps (by intro; split <;> simp)

theorem X_le : X ps a ≤ Z ps := by
  apply mono ps
  intro s
  by_cases h : s = {a}
  · simp [h,live]
  simp [h,live]; split <;> simp

theorem X_C (h : b ≠ a) : X ps a ≤ C ps a b := by
  apply mono ps
  intro s
  by_cases he : s = {a}
  · simp [he,h]
  simp [he]; split <;> simp

theorem rest : Z ps - X ps a ≤ ∑ b ∈ univ.erase a, A ps b := by
  have he := linear ps 1 (-1) live (fun s => if s = {a} then 1 else 0)
  simp only [one_mul,neg_one_mul,← sub_eq_add_neg] at he
  unfold Z X A
  rw [← he,← sumE]
  apply mono ps
  intro s
  by_cases hs : s ⊆ {a}
  · have hi : s = ∅ ∨ s = {a} := by
      by_cases ha : a ∈ s
      · exact Or.inr (Subset.antisymm hs (singleton_subset_iff.mpr ha))
      left
      exact eq_empty_iff_forall_notMem.mpr fun i hi => ha ((mem_singleton.mp (hs hi)) ▸ hi)
    rcases hi with rfl|rfl
    · have hn : (∅ : Finset (Fin k)) ≠ {a} := by
        intro he'
        have hmem : a ∈ (∅ : Finset (Fin k)) := he'.symm ▸ mem_singleton_self a
        simp at hmem
      simp [live,hn]
    · simp [live]
  obtain ⟨b,hb,ha⟩ := not_subset.mp hs
  have hu := single_le_sum (s := univ.erase a) (f := fun i => if i ∈ s then (1:ℝ) else 0)
    (fun _ _ => by split <;> simp) (mem_erase.mpr ⟨by simpa using ha,mem_univ b⟩)
  rw [ite_eq_left hb] at hu
  apply le_trans _ hu
  unfold live
  split_ifs <;> norm_num
end Response.ER.Channel
