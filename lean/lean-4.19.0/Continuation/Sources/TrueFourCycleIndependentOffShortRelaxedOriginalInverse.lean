module

public import TrueFourCycleIndependentOffShortOriginalZeroCompatibility
public import TrueFourCycleIndependentOffShortDecoratedTrunkEquiv
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.BookJointSurvival JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical
noncomputable section

theorem off_short_nodup_faces_admit_parents {G : Graph} {T : Finset Offer}
    (P : List (OffNativeTrunkStep G T)) :
    ∀ (p : Option Offer), (P.map (fun a=>some a.face.val)).Nodup →
      p ∉ P.map (fun a=>some a.face.val) → offNativeTrunkNoParent p P := by
  induction P with
  | nil => intro p _ _; trivial
  | cons a P ih =>
    intro p hN hP
    rw [List.map_cons,List.nodup_cons] at hN
    refine ⟨?_,ih _ hN.2 hN.1⟩
    intro he
    apply hP
    simp only [List.map_cons,List.mem_cons]
    exact Or.inl he.symm

theorem off_short_raw_last_avoids_local_face {G : Graph} {T : Finset Offer}
    (σ : Offer) (P : List (OffNativeTrunkStep G T))
    (hσ : some σ∉P.map (fun a=>some a.face.val)) :
    some σ≠degreeGateWordLast none (P.map OffNativeTrunkStep.raw) := by
  induction P using List.reverseRecOn with
  | nil => simp [degreeGateWordLast]
  | append_singleton P a ih =>
    intro he
    have hLast : degreeGateWordLast none ((P++[a]).map OffNativeTrunkStep.raw) = some a.face.val := by
      simp [List.map_append,off_native_word_last_append,degreeGateWordLast,OffNativeTrunkStep.raw]
    rw [hLast] at he
    apply hσ
    simp [he]

/-- Reverse a clean true trunk and attach the local marks. This is
the surjectivity direction on raw admitted words, prior to choosing
the unique actual derivative orientation. -/
theorem off_short_relaxed_to_original_pair
    {G : Graph} {T : Finset Offer} (hw : ∀ τ∈T,Eligible G τ)
    (e f : CutEdge G) (B : List (OffNativeTrunkStep G T))
    (hB : offNativeTrunkChain hw f B e)
    (σ τ : Offer) (j j' : Edge) (U V : DegreeGateWord) (d : ℕ)
    (hN : (B.map (fun a=>some a.face.val)).Nodup)
    (hσ : some σ∉B.map (fun a=>some a.face.val))
    (hL : DegreeGateWordOfferOK T f.val (d-B.length) ((σ,j)::U) τ)
    (hR : DegreeGateWordOfferOK T f.val (d-B.length) ((σ,j')::V) τ)
    (hCut : ¬DegreeGateSharedIndex ((σ,j)::U) ((σ,j')::V) 1) :
    let P := B.reverse.map OffNativeTrunkStep.flip
    let D : OffShortRawParts := ⟨P.map OffNativeTrunkStep.raw,σ,j,j',U,V⟩
    D.earlier.length=B.length ∧ degreeGateWordEnd e.val D.earlier=f.val ∧
      offShortOriginalAdmitted T e.val d B.length τ D.leftWord D.rightWord := by
  intro P D
  have hC : offNativeTrunkChain hw e P f := off_native_trunk_chain_reverse hw B f e hB
  have hFaces : P.map (fun a=>some a.face.val) =
      (B.map (fun a=>some a.face.val)).reverse := by
    simp [P,OffNativeTrunkStep.flip,List.map_map,List.map_reverse,Function.comp_def]
  have hPN : (P.map (fun a=>some a.face.val)).Nodup := by
    rw [hFaces]
    exact List.nodup_reverse.mpr hN
  have hPσ : some σ∉P.map (fun a=>some a.face.val) := by simpa only [hFaces,List.mem_reverse] using hσ
  have hPar := off_short_nodup_faces_admit_parents P none hPN (by simp [List.mem_map])
  have hOk := (off_native_decorated_raw_allowed hw P e f none hC).mpr hPar
  have hEnd : degreeGateWordEnd e.val D.earlier=f.val := off_native_decorated_raw_end hw P e f hC
  have hLen : D.earlier.length=B.length := by simp [D,P]
  refine ⟨hLen,hEnd,?_⟩
  have hh : offShortLocalAdmitted T e.val d τ D := by
    refine ⟨hOk,off_short_raw_last_avoids_local_face σ P hPσ,?_,?_,hCut⟩
    · change DegreeGateWordOfferOK T (degreeGateWordEnd e.val D.earlier)
        (d-D.earlier.length) ((σ,j)::U) τ
      rwa [hEnd,hLen]
    · change DegreeGateWordOfferOK T (degreeGateWordEnd e.val D.earlier)
        (d-D.earlier.length) ((σ,j')::V) τ
      rwa [hEnd,hLen]
  have ha := (off_short_exact_pair_admission_iff T e.val d τ D).mpr hh
  simpa only [offShortOriginalAdmitted,hLen] using ha

end
end JSP960.TrueFourCycle
