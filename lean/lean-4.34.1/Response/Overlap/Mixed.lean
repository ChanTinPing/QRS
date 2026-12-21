module

public import Response.Overlap.Charge
@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace Response.Overlap
variable {I : Type} [Fintype I] {k : ℝ}
variable {x : I → I → ℝ} (h : Bistochastic x)
include h in
theorem mixed (r : I → ℝ) (A : Finset I) (p : I → I)
    (hcard : k = Fintype.card I) (hk : 1000 ≤ k)
    (ha : A.Nonempty) (hb : (Aᶜ).Nonempty)
    (hl : ∀ i ∈ A, Peak k (x i) (r i) (p i))
    (hs : ∀ i ∈ Aᶜ, Flat k (x i) (r i)) :
    ∑ i, r i ≤ -(0.4:ℝ) := by
  let C := A.image p
  have hc : C.card = A.card :=
    card_image_of_injOn (inject h fun i hi => (hl i hi).big)
  have ht : (Cᶜ).card = (Aᶜ).card := by simp only [card_compl,hc]
  have he : k = A.card + ((Aᶜ).card:ℝ) := by
    rw [hcard,← Nat.cast_add,add_comm,card_compl_add_card]
  have ha' : (1:ℝ) ≤ A.card := by exact_mod_cast card_pos.mpr ha
  have hb' : (1:ℝ) ≤ (Aᶜ).card := by exact_mod_cast card_pos.mpr hb
  have hp (i : I) (hi : i ∈ A) : p i ∉ Cᶜ :=
    notMem_compl.mpr (mem_image_of_mem p hi)
  apply le_of_mul_le_mul_left _ (show 0 < k by linarith)
  rw [mul_comm k (-0.4)]
  by_cases hn : (Cᶜ).card ≤ 100
  · apply le_trans _ (small_gap hk he hb')
    exact charge h r A C hc k (2*k) 0.6 (-1.8*k)
      (fun i hi => (hl i hi).narrow _ (hp i hi) hn)
      (fun i hi => (hs i hi).tight (by linarith) (h.row i) C hn)
  rw [ht] at hn
  have hn' : 100 ≤ ((Aᶜ).card:ℝ) := by exact_mod_cast le_of_not_ge hn
  apply le_trans _ (large_gap hk he ha' hn')
  apply charge h r A C hc k (0.88*k)
  · exact fun i hi => (hl i hi).wide _ (hp i hi)
  intro i hi
  simpa only [hc] using (hs i hi).deficit C
end Response.Overlap
