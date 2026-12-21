module

public import TrueFourCycleIndependentOffShortSoleAliasWheelSeedSizes
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical
noncomputable section

/-- With fixed lengths and outer trunk, the ordered wheel labels
recover the actual pair of native words. The actual old mark
requires one further label, not one per arm. -/
theorem off_short_actual_old_wheel_label_reconstructs_marks
    (x s t y z : ℕ) (L R L' R' : List ℕ) (W V W' V' : DegreeGateWord)
    (σ τ τ' : Offer) (sExit tExit : Edge) (P : DegreeGateWord) (e : Edge)
    (hL : L.length=L'.length)
    (hR : (t::R).reverse.head?=some y) (hR' : (t::R').reverse.head?=some y)
    (hCode : offShortAliasJoinedRim (s::L) (t::R)=
      offShortAliasJoinedRim (s::L') (t::R'))
    (hWL : OffShortAliasRimTrace x s L W) (hWR : OffShortAliasRimTrace x t R V)
    (hWL' : OffShortAliasRimTrace x s L' W') (hWR' : OffShortAliasRimTrace x t R' V')
    (hτ : faceVerts τ={x,y,z}) (hτ' : faceVerts τ'={x,y,z}) :
    (e,(P++(σ,sExit)::W,P++(σ,tExit)::V),τ) =
    (e,(P++(σ,sExit)::W',P++(σ,tExit)::V'),τ') := by
  obtain ⟨hL',hR'⟩ := off_short_alias_joined_rim_injective (s::L) (t::R)
    (s::L') (t::R') y (by simp [hL]) hR hR' hCode
  have h₁ : W=W' := off_short_alias_rim_trace_unique x s L W W' hWL
    ((List.cons.inj hL').2.symm ▸ hWL')
  have h₂ : V=V' := off_short_alias_rim_trace_unique x t R V V' hWR
    ((List.cons.inj hR').2.symm ▸ hWR')
  have h₃ : τ=τ' := offer_eq_of_verts_eq (hτ.trans hτ'.symm)
  rw [h₁,h₂,h₃]

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
