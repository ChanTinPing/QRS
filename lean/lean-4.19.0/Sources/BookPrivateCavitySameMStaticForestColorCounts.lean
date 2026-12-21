module

public import BookPrivateCavitySameMStaticForestColors
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open Reservoir
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def forestColourRoster (N : V→Finset V) (S : Finset V) (ps : List (List V)) :
    Finset (V→Bool) := by
  classical
  exact Finset.univ.filter (fun c=>colorsAlternateOn N (forestTouched S ps) c ∧
    (∀ x,x∉forestTouched S ps→c x=false))

theorem forestColour_card_le (N : V→Finset V) (ks : List ℕ) (S : Finset V) (ps : List (List V))
    (hps : ps∈forestAttachmentRoster N ks S) :
    (forestColourRoster N S ps).card≤2^S.card := by
  classical
  have hc : (Finset.univ : Finset ({x // x∈S}→Bool)).card=2^S.card := by
    simp [Fintype.card_fun]
  rw [←hc]
  apply Finset.card_le_card_of_injOn (fun f (x : {x // x∈S})=>f x.1)
  · simp
  · intro f hf e he h
    unfold forestColourRoster at hf he
    obtain ⟨hF,hF'⟩ := (Finset.mem_filter.mp hf).2
    obtain ⟨hE,hE'⟩ := (Finset.mem_filter.mp he).2
    funext x
    by_cases hx : x∈forestTouched S ps
    · exact forest_colors_determined_from_seeds N ks S ps hps f e hF hE
        (fun z hz=>congrFun h ⟨z,hz⟩) x hx
    · rw [hF' x hx,hE' x hx]

end JSP960.BookPrivateCavity.SameM
