module

public import TrueFourCycleIndependentOffNativeMinimalDisjointPhysicalBand
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

/-- Literal child at a cut in a realized arm. Both pieces retain
exactly the original events; an empty arm consumes no switch. -/
def offNativeAtlasCutResource (s : Edge) (W : List (Offer×Edge)) (j : ℕ) : Edge :=
  if j=0 then s else ((W[j-1]?).map Prod.snd).getD s

theorem off_native_actual_atlas_cut_resource
    (C : DegreeGateCoverChart) (s e : Edge) (W : List (Offer×Edge))
    (h : OffShortAtlasArm C s W e) (j : ℕ) (hj : j≤W.length) :
    let t := offNativeAtlasCutResource s W j
    OffShortAtlasArm C s (W.take j) t ∧ OffShortAtlasArm C t (W.drop j) e := by
  induction h generalizing j with
  | empty =>
    have h0 : j=0 := by simpa using hj
    subst j
    exact ⟨by constructor,by constructor⟩
  | step hm ht hV ih =>
    rename_i m t e V
    cases j with
    | zero =>
      simpa only [offNativeAtlasCutResource,if_pos rfl,List.take_zero,List.drop_zero] using
        (show OffShortAtlasArm C (degreeGateBirthParent m) [] (degreeGateBirthParent m) ∧
          OffShortAtlasArm C (degreeGateBirthParent m) ((m,t)::V) e from
          ⟨by constructor,OffShortAtlasArm.step hm ht hV⟩)
    | succ j =>
      have hj' : j≤V.length := by simpa using hj
      have hR : offNativeAtlasCutResource (degreeGateBirthParent m) ((m,t)::V) (j+1)=
          offNativeAtlasCutResource t V j := by
        cases j with
        | zero => simp [offNativeAtlasCutResource]
        | succ n =>
          have hn : n < V.length := hj'
          simp [offNativeAtlasCutResource,List.getElem?_eq_getElem hn]
      obtain ⟨hL,hR'⟩ := ih j hj'
      change OffShortAtlasArm C (degreeGateBirthParent m) (((m,t)::V).take (j+1))
        (offNativeAtlasCutResource (degreeGateBirthParent m) ((m,t)::V) (j+1)) ∧ _
      rw [hR]
      simpa only [List.take_succ_cons,List.drop_succ_cons] using
        (show OffShortAtlasArm C (degreeGateBirthParent m) ((m,t)::V.take j)
            (offNativeAtlasCutResource t V j) ∧
          OffShortAtlasArm C (offNativeAtlasCutResource t V j) (V.drop j) e from
          ⟨OffShortAtlasArm.step hm ht hL,hR'⟩)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
