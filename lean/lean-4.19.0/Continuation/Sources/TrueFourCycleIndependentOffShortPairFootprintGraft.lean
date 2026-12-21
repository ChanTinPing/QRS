module

public import TrueFourCycleIndependentOffShortForwardFaceFootprint
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.BookJointSurvival
open scoped Classical
noncomputable section

theorem off_raw_faceVerts_append (P Q : DegreeGateWord) :
    offRawFaceVerts (P++Q)=offRawFaceVerts P∪offRawFaceVerts Q := by
  induction P with
  | nil => simp [offRawFaceVerts]
  | cons x P ih =>
    rcases x with ⟨t,f⟩
    simp [offRawFaceVerts,ih,Finset.union_assoc]

def offNativePairFootprint (e : Edge) (W V : DegreeGateWord) : Finset ℕ :=
  ({e.1,e.2}:Finset ℕ)∪offRawFaceVerts W∪offRawFaceVerts V

/-- The initial pivot endpoints are already present in the first
physical triangle when the word is nonempty. -/
theorem off_short_initial_endpoints_in_first_face (T : Finset Offer)
    (e : Edge) (p : Option Offer) (W : DegreeGateWord) (hW : W≠[])
    (hA : degreeGateAllowedWord T e p W) :
    ({e.1,e.2}:Finset ℕ)⊆offRawFaceVerts W := by
  cases W with
  | nil => exact (hW rfl).elim
  | cons f W =>
    obtain ⟨_,_,hE,_,_,_⟩ := hA
    have h := face_edge_endpoints (mem_faceEdges.mpr hE)
    intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases f with ⟨τ,v⟩
    change x∈faceVerts τ∪offRawFaceVerts W
    rcases hx with rfl|rfl
    · exact Finset.mem_union_left _ h.1
    · exact Finset.mem_union_left _ h.2

theorem off_short_raw_pair_footprint_graft
    (T : Finset Offer) (e : Edge) (P W V : DegreeGateWord)
    (hP : degreeGateAllowedWord T e none P)
    (hW : W≠[])
    (hAW : degreeGateAllowedWord T (degreeGateWordEnd e P) none W) :
    offNativePairFootprint e (P++W) (P++V) =
      offNativePairFootprint (degreeGateWordEnd e P) W V∪offRawFaceVerts P := by
  by_cases hp : P=[]
  · subst P
    simp [offNativePairFootprint,degreeGateWordEnd,offRawFaceVerts]
  · have hSubP := off_short_initial_endpoints_in_first_face T e none P hp hP
    have hSubW := off_short_initial_endpoints_in_first_face T _ none W hW hAW
    unfold offNativePairFootprint
    rw [off_raw_faceVerts_append,off_raw_faceVerts_append]
    ext x
    simp only [Finset.mem_union]
    constructor
    · rintro ((hx|hx|hx)|hx|hx)
      · exact Or.inr (hSubP hx)
      · exact Or.inr hx
      · exact Or.inl (Or.inl (Or.inr hx))
      · exact Or.inr hx
      · exact Or.inl (Or.inr hx)
    · rintro (((hx|hx)|hx)|hx)
      · exact Or.inl (Or.inr (Or.inr (hSubW hx)))
      · exact Or.inl (Or.inr (Or.inr hx))
      · exact Or.inr (Or.inr hx)
      · exact Or.inr (Or.inl hx)

end
end JSP960.TrueFourCycle
