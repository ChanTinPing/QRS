module

public import Response.ER.Rescale
public import Response.ER.Double
public import Response.ER.Multiplicity
public import Response.ER.Fair
@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace Response.ER.Warning.Net
open Balance
variable {S V C T L : Type} [Fintype S] [Fintype V] [Fintype C] [Fintype T]
  (G : Net S V) (f : T → V → C → ℝ) (δ : ℝ)

def colours (m : S → Option C) :=
  (balanced (G.observe m f) δ).image (fun a => a.val)

structure Eligible (T : Type) [Fintype T] (g : V → L) (r b : ℕ) (m : S → Option C) : Prop where
  valid : ∃ h B, G.Valid m h ∧ b ≤ Finset.card B ∧ (∀ v ∈ B, h v = none) ∧
    ∀ i, G.residual m i → G.src i ∉ B
  few : (G.exceptional m).card ≤ r
  stable : Stable g G m
  small : 2 * Fintype.card T * ∑ i, ((block g i).card:ℝ) ≤ δ^2

set_option maxHeartbeats 420000 in
theorem bound_pairs {bad : Finset S} {k r b : ℕ} (hk : 0 < k)
    (hs : G.locallySparse bad k) (hr : ∀ i, G.rev i ≠ i)
    (u : Finset (S → Option C)) (s : Finset ((S → Option C) × (S → Option C)))
    (w : Finset ((V → C) × (V → C))) (g : (S → Option C) → V → L)
    (hu : ∀ m ∈ u, G.Eligible (T := T) δ (g m) r b m)
    (ha : ∀ p ∈ s, p.1 ∈ u ∧ p.2 ∈ u)
    (hw : ∀ p ∈ s, ∀ a ∈ G.colours f δ p.1, ∀ d ∈ G.colours f δ p.2, (a,d) ∈ w)
    (hf : ∀ t v c, f t v c ∈ Set.Icc (0:ℝ) 1) (hd : 0 < δ)
    {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) :
    (s.card : ℝ) * (2^b * t^r)^2 ≤
      w.card * (2 * ((t+1)^Fintype.card V * 2^(bad.card + Fintype.card S / k)))^2 := by
  let F := G.colours f δ
  have hl : ∀ m ∈ u, (2^b+1)/2 ≤ (F m).card := by
    intro m hm
    obtain ⟨h,B,hh,hB,h₁,h₂⟩ := (hu m hm).valid
    have he := (Nat.pow_le_pow_right (by decide : 0 < 2) hB).trans
      (plentiful hh hr B h₁ h₂ (hu m hm).stable f hf hd (hu m hm).small)
    unfold F colours
    rw [card_image_of_injective _ Subtype.val_injective]
    omega
  let J := fun a => u.filter (fun m => a ∈ F m)
  let M := univ.sup (fun a => (J a).card)
  have hM : (M:ℝ) * t^r ≤ (t+1)^Fintype.card V * 2^(bad.card + Fintype.card S / k) := by
    by_cases hn : (univ : Finset (V → C)).Nonempty
    · obtain ⟨a,_,he⟩ := exists_mem_eq_sup _ hn (fun a => (J a).card)
      unfold M
      rw [he]
      apply G.multiplicity hk hs _ a _ _ _ ht ht'
      · intro m hm
        obtain ⟨h,_,hh,_⟩ := (hu m (mem_filter.mp hm).1).valid
        exact ⟨h,hh⟩
      · intro m hm
        obtain ⟨a',_,rfl⟩ := mem_image.mp (mem_filter.mp hm).2
        exact a'.property.1
      exact fun m hm => (hu _ (mem_filter.mp hm).1).few
    simp [M,not_nonempty_iff_eq_empty.mp hn]
    positivity
  apply rescale (pow_nonneg ht.le r) hM
  apply pair_count s w u F ha hl hw
  intro a
  refine le_trans ?_ (le_sup (f := fun x => (J x).card) (mem_univ a))
  apply card_le_card
  intro m hm
  simpa only [J,mem_filter] using hm
end Response.ER.Warning.Net
