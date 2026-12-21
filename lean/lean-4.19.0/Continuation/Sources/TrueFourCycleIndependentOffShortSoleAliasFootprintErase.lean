module

public import TrueFourCycleIndependentOffShortSoleAliasActualTipSum
@[expose] public section
namespace JSP960.TrueFourCycle
open Finset
open scoped Classical
noncomputable section

theorem off_short_single_defect_erase_inj
    (U : Finset ℕ) (φ : ℕ→ℕ) (b c : ℕ)
    (hb : b∈U) (hc : c∈U) (hne : b≠c) (hSame : φ b=φ c)
    (hDefect : U.card-(U.image φ).card=1) :
    Set.InjOn φ ((U.erase c : Finset ℕ) : Set ℕ) := by
  have hImg : (U.erase c).image φ=U.image φ := by
    ext y
    constructor
    · intro hy
      exact Finset.image_subset_image (f:=φ) (Finset.erase_subset c U) hy
    · intro hy
      obtain ⟨u,hu,hue⟩ := Finset.mem_image.mp hy
      by_cases he : u=c
      · subst u
        exact Finset.mem_image.mpr ⟨b,Finset.mem_erase.mpr ⟨hne,hb⟩,hSame.trans hue⟩
      · exact Finset.mem_image.mpr ⟨u,Finset.mem_erase.mpr ⟨he,hu⟩,hue⟩
  apply Finset.card_image_iff.mp
  rw [hImg,Finset.card_erase_of_mem hc]
  have hLe : (U.image φ).card≤U.card := Finset.card_image_le
  omega

end
end JSP960.TrueFourCycle
