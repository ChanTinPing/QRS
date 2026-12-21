module

public import TrueFourCycleIndependentOffShortRerootedAdmission
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

/-- Both retained actual marked words canonically lift after
re-rooting at the incoming pivot. Their depth is reduced by
the earlier trunk, not by the terminal common birth. -/
theorem off_short_reroot_native_pair
    (T : Finset Offer) (e : Edge) (d k : ℕ) (base τ : Offer)
    (W V : DegreeGateWord) (hBoth : DegreeGateSharedIndex W V k)
    (hW : DegreeGateWordOfferOK T e d W τ)
    (hV : DegreeGateWordOfferOK T e d V τ)
    (hNe : W≠V)
    (hSorted : ∀ P : DegreeGateWord,degreeGateAllowedWord T e none P →
      (degreeGateWordEnd e P).1≤(degreeGateWordEnd e P).2) :
    ∃ D : OffShortRawParts,
      D.earlier.length=k ∧ D.leftWord=W ∧ D.rightWord=V ∧
      let f := degreeGateWordEnd e D.earlier
      let j := d-D.earlier.length
      let C := degreeGateLayers T (degreeGateCoverStart f.1 f.2 base) j
      let hs := degree_gate_tree_layers T _ (degree_gate_tree_start f.1 f.2 base) j
      ∃ (u v : Offer) (hu : u∈C.roster) (hv : v∈C.roster), u≠v ∧
        degreeGateOfferAddress C hs u hu=((D.terminal,D.leftStart)::D.left,τ) ∧
        degreeGateOfferAddress C hs v hv=((D.terminal,D.rightStart)::D.right,τ) := by
  obtain ⟨D,hLen,hWL,hVR⟩ := off_short_native_raw_parts_exist W V k hBoth
  have hL' : DegreeGateWordOfferOK T e d
      (D.earlier++(D.terminal,D.leftStart)::D.left) τ := by
    simpa only [←hWL,OffShortRawParts.leftWord,List.append_assoc,List.singleton_append] using hW
  have hR' : DegreeGateWordOfferOK T e d
      (D.earlier++(D.terminal,D.rightStart)::D.right) τ := by
    simpa only [←hVR,OffShortRawParts.rightWord,List.append_assoc,List.singleton_append] using hV
  obtain ⟨hP,_,hA⟩ := (off_short_reroot_mark_word_exact T e d D.earlier D.left
    D.terminal τ D.leftStart).mp hL'
  obtain ⟨_,_,hB⟩ := (off_short_reroot_mark_word_exact T e d D.earlier D.right
    D.terminal τ D.rightStart).mp hR'
  let f := degreeGateWordEnd e D.earlier
  let j := d-D.earlier.length
  have hf : canonicalEdge f.1 f.2=f :=
    Prod.ext (min_eq_left (hSorted _ hP)) (max_eq_right (hSorted _ hP))
  change DegreeGateWordOfferOK T f j _ _ at hA hB
  rw [←hf] at hA hB
  obtain ⟨u,hu,hUA⟩ := (degree_gate_physical_ball_offers f.1 f.2 base T j
    ((D.terminal,D.leftStart)::D.left) τ).mpr hA
  obtain ⟨v,hv,hVA⟩ := (degree_gate_physical_ball_offers f.1 f.2 base T j
    ((D.terminal,D.rightStart)::D.right) τ).mpr hB
  refine ⟨D,hLen,hWL,hVR,u,v,hu,hv,?_,hUA,hVA⟩
  intro heq
  subst v
  apply hNe
  rw [←hWL,←hVR]
  simp only [OffShortRawParts.leftWord,OffShortRawParts.rightWord,List.append_assoc,List.singleton_append]
  exact congrArg (List.append D.earlier) (congrArg Prod.fst (hUA.symm.trans hVA))

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
