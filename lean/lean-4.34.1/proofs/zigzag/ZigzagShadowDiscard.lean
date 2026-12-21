module

public import ZigzagShadowVariance
public import Response.Zigzag.Indexed
@[expose] public section

open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.Shadow
open Residue
variable {n b : ℕ}

def kept (V : Block n) (b : ℕ) := univ.filter (fun s : Label n b => s.val ⊆ V)

theorem kept_card (V : Block n) (b : ℕ) : (kept V b).card = V.card.choose b := by
  have h : (kept V b).image Subtype.val = powersetCard b V := by
    ext D
    constructor
    · intro h
      obtain ⟨t,ht,rfl⟩ := mem_image.mp h
      exact mem_powersetCard.mpr ⟨(mem_filter.mp ht).2,(mem_powersetCard.mp t.property).2⟩
    intro h
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp h
    have hd : D ∈ powersetCard b (univ : Block n) := mem_powersetCard.mpr ⟨subset_univ D,hc⟩
    exact mem_image.mpr ⟨⟨D,hd⟩,mem_filter.mpr ⟨mem_univ _,hs⟩,rfl⟩
  rw [← card_image_of_injective _ Subtype.val_injective,h,card_powersetCard]

theorem discarded (V : Block n) (b : ℕ) (G : Graph n) :
    (count b G:ℝ) - expected n b - (hits (kept V b) G - expected V.card b) =
      hits (kept V b)ᶜ G - meanHits (kept V b)ᶜ := by
  have ht : hits (kept V b) G + hits (kept V b)ᶜ G = count b G := by
    unfold hits
    rw [sum_add_sum_compl,← miss_sum]
  have hv : V.card ≤ n := by simpa using card_le_univ V
  rw [← ht,meanHits,card_compl,Zigzag.size,kept_card,
    Nat.cast_sub (Nat.choose_mono _ hv),expected,expected]
  ring

theorem discard_mean (V : Block n) (hn : 0 < n) (hb : b ≤ V.card) :
    meanHits (kept V b)ᶜ ≤ (b:ℝ)*(((n-V.card:ℕ):ℝ)+b)/n * expected n b := by
  have hv : V.card ≤ n := by simpa using card_le_univ V
  have h := Indexed.rate_base n (n-V.card) b (by omega) hn
  rw [Nat.sub_sub_self hv] at h
  rw [meanHits,card_compl,Zigzag.size,kept_card,expected,← mul_div_assoc]
  exact div_le_div_of_nonneg_right h (by positivity)

#print axioms discarded
#print axioms discard_mean
end Response.Zigzag.Replica.Shadow
