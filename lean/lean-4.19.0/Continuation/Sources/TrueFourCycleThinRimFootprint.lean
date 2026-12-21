module

public import TrueFourCycleThinLinkArmGraft
public import TrueFourCycleIndependentOffShortPairFootprintGraft
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy

open Finset JSP960.TrueFourCycle JSP960.RemovalProcess JSP960.TerminalInvariants
open scoped Classical
noncomputable section

/-- Reading the three vertices in every actual arm face yields exactly
the anchor, initial endpoint, and the tape's reached labels. -/
theorem off_thin_rim_trace_face_footprint
    (x s : ℕ) (L : List ℕ) (W : DegreeGateWord)
    (h : OffShortAliasRimTrace x s L W) :
    ({x,s} : Finset ℕ) ∪ offRawFaceVerts W = {x,s} ∪ L.toFinset := by
  induction L generalizing s W with
  | nil =>
    cases W with
    | nil => simp [offRawFaceVerts]
    | cons step rest => simp [OffShortAliasRimTrace] at h
  | cons y R ih =>
    cases W with
    | nil => simp [OffShortAliasRimTrace] at h
    | cons step rest =>
      rcases step with ⟨τ,e⟩
      obtain ⟨hFace, _, _, hRest⟩ := h
      have hTail := ih y rest hRest
      have hTriple : ({x,s,y} : Finset ℕ) = {s} ∪ {x,y} := by
        ext i
        simp only [mem_insert,mem_singleton,mem_union]
        tauto
      rw [offRawFaceVerts,hFace,hTriple,union_assoc,hTail]
      ext i
      simp only [List.toFinset_cons,mem_insert,mem_singleton,mem_union]
      tauto

/-- Every face in the two grafted arms is included exactly once in the
set footprint. The trunk records the two starting edges already. -/
theorem off_thin_grafted_pair_face_footprint
    (e : Edge) (P Q W V : DegreeGateWord) (x s t : ℕ) (L R : List ℕ)
    (hL : OffShortAliasRimTrace x s L W)
    (hR : OffShortAliasRimTrace x t R V) :
    let B := offNativePairFootprint e P Q
    ({x,s} : Finset ℕ) ⊆ B →
    ({x,t} : Finset ℕ) ⊆ B →
    offNativePairFootprint e (P ++ W) (Q ++ V) = B ∪ L.toFinset ∪ R.toFinset := by
  intro B hLeft hRight
  have leftEq := congrArg (fun S : Finset ℕ => B ∪ S)
    (off_thin_rim_trace_face_footprint x s L W hL)
  have rightEq := congrArg (fun S : Finset ℕ => B ∪ S)
    (off_thin_rim_trace_face_footprint x t R V hR)
  simp only [← union_assoc, union_eq_left.mpr hLeft] at leftEq
  simp only [← union_assoc, union_eq_left.mpr hRight] at rightEq
  calc
    _ = B ∪ offRawFaceVerts W ∪ offRawFaceVerts V := by
      simp only [B,offNativePairFootprint,off_raw_faceVerts_append]
      ac_rfl
    _ = B ∪ L.toFinset ∪ offRawFaceVerts V := by rw [leftEq]
    _ = (B ∪ offRawFaceVerts V) ∪ L.toFinset := by ac_rfl
    _ = (B ∪ R.toFinset) ∪ L.toFinset := by rw [rightEq]
    _ = _ := by ac_rfl

/-- With two nonempty arms, the single new meeting label appears at
their two terminal slots. All earlier reached labels are distinct
and outside the recorded trunk. -/
theorem off_thin_pair_footprint_card_new_meeting
    (B : Finset ℕ) (L R : List ℕ) (y : ℕ)
    (hN : (L ++ R ++ [y]).Nodup) (hFresh : Disjoint B (L ++ R ++ [y]).toFinset) :
    (B ∪ (L ++ [y]).toFinset ∪ (R ++ [y]).toFinset).card + 1 =
      B.card + (L ++ [y]).length + (R ++ [y]).length := by
  have hSet : B ∪ (L ++ [y]).toFinset ∪ (R ++ [y]).toFinset =
      B ∪ (L ++ R ++ [y]).toFinset := by
    ext i
    simp only [mem_union,List.mem_toFinset,List.mem_append,List.mem_singleton]
    tauto
  rw [hSet,card_union_of_disjoint hFresh,List.toFinset_card_of_nodup hN]
  simp only [List.length_append,List.length_cons,List.length_nil,zero_add]
  omega

/-- With one empty arm its initial endpoint is the meeting label.
The nonempty arm brings back this old label exactly once. -/
theorem off_thin_pair_footprint_card_old_meeting
    (B : Finset ℕ) (R : List ℕ) (y : ℕ) (hy : y ∈ B)
    (hN : R.Nodup) (hFresh : Disjoint B R.toFinset) :
    (B ∪ (R ++ [y]).toFinset).card + 1 = B.card + (R ++ [y]).length := by
  have hSet : B ∪ (R ++ [y]).toFinset = B ∪ R.toFinset := by
    ext i
    simp only [mem_union,List.mem_toFinset,List.mem_append,List.mem_singleton]
    constructor
    · rintro (hi | hi | rfl)
      · exact Or.inl hi
      · exact Or.inr hi
      · exact Or.inl hy
    · exact fun hi => hi.imp_right Or.inl
  rw [hSet,card_union_of_disjoint hFresh,List.toFinset_card_of_nodup hN]
  simp [Nat.add_assoc]

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
